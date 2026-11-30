-- Prove2me | Theorems.hex_63.hex_87.Thm_NRR_EMP_augmentedPairing_pos_of_gauge_large
-- name    : NRR.EMP.augmentedPairing_pos_of_gauge_large
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:52.917519+00:00
-- url     : https://prove2.me/theorems/63878cdb-e9aa-55aa-bdb7-a37e3c153296
-- title:
--   EMP: augmented Pairing pos of gauge large
-- statement:
--   The EMP construction uses the augmented Pairing pos of gauge large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L316-L359
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L316-L359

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

theorem NRR.EMP.augmentedPairing_pos_of_gauge_large
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : WeightE' n)
    (hlarge :
      (n : Real) * (powerGapBound K s + 1) +
          (powerGapBound K s * K.area + 1) <
        weightCoercivityGauge (fun i => w i)) :
    0 < inner Real w (augmentedAreaDeviation K s hn hs w) := by sorry
