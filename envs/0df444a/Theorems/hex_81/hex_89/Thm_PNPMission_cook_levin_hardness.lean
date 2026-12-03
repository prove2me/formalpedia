-- Prove2me | Theorems.hex_81.hex_89.Thm_PNPMission_cook_levin_hardness
-- name    : PNPMission.cook_levin_hardness
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T00:39:54.100041+00:00
-- url     : https://prove2.me/theorems/8189ecf6-94dc-59b7-90b7-edf0bb261317
-- title:
--   Cook–Levin: every NP language reduces to CNF satisfiability
-- statement:
--   For every language $L\in\mathrm{NP}$ there is a polynomial-time computable map $f$ on bit strings such that
--   $$x\in L\iff f(x)\in \mathrm{SAT}\qquad\text{for every bit string }x,$$
--   where $\mathrm{SAT}$ is the set of encodings of satisfiable CNF formulas. Polynomial time, $\mathrm{NP}$ and the encodings are those of the definitions `PNPMission_Complexity` and `PNPMission_Instances` (Mathlib's multi-stack Turing machines, `Turing.TM2ComputableInPolyTime`).
--
--   This is the hardness half of the Cook–Levin theorem.
-- source:
--   S. Cook, The complexity of theorem-proving procedures, STOC 1971, Theorem 1; L. Levin, Universal sequential search problems, 1973

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.cook_levin_hardness :
    ∀ L : Set (List Bool), InNP L →
      ∃ f : List Bool → List Bool, PolyTimeComputable f ∧ ∀ x : List Bool, x ∈ L ↔ f x ∈ SatLang := by sorry
