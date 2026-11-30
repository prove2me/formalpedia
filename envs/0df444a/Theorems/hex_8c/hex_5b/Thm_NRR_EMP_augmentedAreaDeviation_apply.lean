-- Prove2me | Theorems.hex_8c.hex_5b.Thm_NRR_EMP_augmentedAreaDeviation_apply
-- name    : NRR.EMP.augmentedAreaDeviation_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:52:10.303445+00:00
-- url     : https://prove2.me/theorems/8c5b9cd1-e2c4-4389-b36a-4f8cfed9291f
-- title:
--   EMP: augmented Area Deviation apply
-- statement:
--   The EMP construction uses the augmented Area Deviation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L168-L174
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L168-L174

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
variable {n : Nat}

theorem NRR.EMP.augmentedAreaDeviation_apply
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : WeightE n) (i : Fin n) :
    augmentedAreaDeviation K s hn hs w i =
      areaDeviation K s (normalizeWeight fun j => w j) i +
        weightMean (fun j => w j) := by sorry

attribute [defeq] NRR.EMP.augmentedAreaDeviation_apply
