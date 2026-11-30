-- Prove2me | Theorems.hex_b1.hex_bc.Thm_NRR_EMP_augmentedAreaDeviation_outward_on_radius
-- name    : NRR.EMP.augmentedAreaDeviation_outward_on_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:30.466382+00:00
-- url     : https://prove2.me/theorems/b1bc61f7-8285-4148-894b-20b5bb5dae7b
-- title:
--   EMP: augmented Area Deviation outward on radius
-- statement:
--   The EMP construction uses the augmented Area Deviation outward on radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L383-L413
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L383-L413

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
open Geometry RealInnerProductSpace
variable {n : Nat}

theorem NRR.EMP.augmentedAreaDeviation_outward_on_radius
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (x : WeightE' n) (hx : ‖x‖ = 1) :
    0 < inner Real x
      (augmentedAreaDeviation K s hn hs
        (equalAreaOutwardRadius K s hn • x)) := by sorry
