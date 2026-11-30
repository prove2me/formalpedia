-- Prove2me | Theorems.hex_5d.hex_9c.Thm_GlobalTheory_EvenCubicNorm_indicator_sum_mul
-- name    : GlobalTheory.EvenCubicNorm.indicator_sum_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T13:05:05.123618+00:00
-- url     : https://prove2.me/theorems/5d9cdc65-3225-44d0-97bc-d7ad40a8c4e7
-- title:
--   Even Cubic Norm: indicator sum mul
-- statement:
--   The Even Cubic Norm construction uses the indicator sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicUnitMultipleFractionRing.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicUnitMultipleFractionRing.lean#L80-L85

import Mathlib
import Definitions.hex_38.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicUnitMultipleFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.EvenCubicNorm
open Finset

theorem GlobalTheory.EvenCubicNorm.indicator_sum_mul {ι : Type*} [DecidableEq ι] (i j k l : ι) (hkl : k ≠ l) :
    (((if i = k then 1 else 0) + (if i = l then 1 else 0)) * ((if j = k then 1 else 0) + (if j = l then 1 else 0)) : ℤ) =
      (if i = k ∧ j = k then 1 else 0) + (if i = l ∧ j = l then 1 else 0) +
        (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by sorry
