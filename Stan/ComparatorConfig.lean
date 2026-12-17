/-
Copyright (c) 2026 Matthew Ballard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Ballard, Formalization
-/
module

public meta import Stan.EmitStandalone

/-!
# Comparator config generation

An emitted standalone file is a *challenge*: it states everything the reader
must trust and leaves the proofs open. `leanprover/comparator` is the tool that
checks a solution against such a challenge, and it needs to be told which
constants are deliberately open. Without that list the emitted file is a
readable document and nothing more -- Comparator rejects it, because the
challenge holds `sorryAx` where the solution holds a proof.

`Comparator/Compare.lean` decides this per constant:

```lean
if definitionTargets.contains solutionConst.name
    || theoremTargets.contains solutionConst.name then
  solutionConst.type.getUsedConstants.forM addWorklist   -- type only
else
  if challengeConst != solutionConst then
    throw "Const does not match between challenge and target"
```

A name in `theorem_names` or `definition_names` is compared on its *type*;
everything else has to agree as a full `ConstantInfo`, value included. Both
lists are also checked up front by `compareAt`: a `theorem_names` entry must
agree on `ConstantVal` (name, universe parameters, type) and a
`definition_names` entry on `ConstantVal` plus `safety`. So listing a name does
not weaken the *statement* -- it only stops the proof from being compared.

That makes the rule for generating the two lists exact.

* Every theorem whose body the emitter replaced with `sorry` goes in
  `theorem_names`. A theorem's value is a proof, so not comparing it is
  proof irrelevance and nothing more.
* A definition goes in `definition_names` **only if the emitter actually
  elided something from its body**. Listing a definition stops Comparator
  checking that challenge and solution agree on its body, which is right when
  the sole difference is a dropped proof subterm and wrong if data could
  differ. When nothing was elided the two bodies are the same text and no
  listing is needed, so an unelided definition is never listed.

Anything else the emitter sorried -- an `opaque`, say -- has no home in either
list and is reported, because it will make the comparison fail.
-/

public meta section

open Lean

namespace Stan.ComparatorConfig

/-- The names an emitted file must declare open, split the way Comparator's
    config splits them. -/
structure Names where
  /-- Theorems whose proof the emitter dropped. -/
  theorems : Array Name := #[]
  /-- Definitions the emitter elided proof content from. -/
  definitions : Array Name := #[]
  /-- Sorried constants that are neither, so neither list can carry them.
      Always empty in a healthy run; reported when not. -/
  unclassified : Array Name := #[]
  deriving Inhabited

/-- Split the constants an emitted file left open into Comparator's two lists.

    `modules` is the assembled output in emission order; `targets` are the
    published theorems, which are added to `theorems` whether or not they were
    reached as ordinary declarations -- they are the point of the challenge.

    Only `.tfbDecl true` entries contribute: those are the commands whose text
    the emitter changed. A `.tfbDecl false` entry is the source verbatim, so
    challenge and solution agree on it by construction and listing it would
    give away a check for nothing. -/
def collect (env : Environment) (modules : Array EmitStandalone.ModuleContent)
    (targets : Array Name) : Names := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut thms : Array Name := #[]
  let mut defs : Array Name := #[]
  let mut other : Array Name := #[]
  let mut push := fun (n : Name) => ()
  let _ := push
  for mc in modules do
    for e in mc.entries do
      -- `.tfbDecl false` is verbatim source: nothing was dropped, so the
      -- bodies match and Comparator should keep checking them.
      unless e.cls == .tfbDecl true do continue
      for n in e.declNames do
        if seen.contains n then continue
        seen := seen.insert n
        -- The environment, not the syntax, says what kind of constant this is:
        -- `lemma` is a macro and `instance` is a `def`, so the command keyword
        -- cannot be trusted to tell a theorem from a definition.
        match env.find? n with
        | some (.thmInfo _) => thms := thms.push n
        | some (.defnInfo _) => defs := defs.push n
        | _ => other := other.push n
  for t in targets do
    unless seen.contains t do
      seen := seen.insert t
      thms := thms.push t
  return { theorems := thms.qsort (·.toString < ·.toString),
           definitions := defs.qsort (·.toString < ·.toString),
           unclassified := other.qsort (·.toString < ·.toString) }

/-- Axioms Comparator permits by default: Lean's own three. Mathlib needs no
    others, and a project that legitimately needs more has to say so itself. -/
def defaultPermittedAxioms : Array Name := #[`propext, `Quot.sound, `Classical.choice]

/-- A whole `comparator.json`, not just the two generated lists: a config that
    is missing `challenge_module` or `permitted_axioms` is not a config
    Comparator will load, and the point of generating it is that it runs. -/
def toJson (challengeModule solutionModule : Name) (names : Names)
    (permittedAxioms : Array Name := defaultPermittedAxioms)
    (enableNanoda : Bool := true) : Json :=
  let strs := fun (ns : Array Name) => Json.arr (ns.map fun n => Json.str n.toString)
  Json.mkObj [
    ("challenge_module", Json.str challengeModule.toString),
    ("solution_module", Json.str solutionModule.toString),
    ("theorem_names", strs names.theorems),
    ("definition_names", strs names.definitions),
    ("permitted_axioms", strs permittedAxioms),
    ("enable_nanoda", Json.bool enableNanoda)
  ]

/-- Where the config goes when `--config` is not given: beside the emitted
    file and named after it, so the pair is obvious and nothing that is
    already called `comparator.json` gets overwritten. -/
def defaultPath (output : System.FilePath) : System.FilePath :=
  match output.parent, output.fileStem with
  | some dir, some stem => dir / (stem ++ ".comparator.json")
  | _, some stem => System.FilePath.mk (stem ++ ".comparator.json")
  | _, none => output.withExtension "comparator.json"

end Stan.ComparatorConfig

end
