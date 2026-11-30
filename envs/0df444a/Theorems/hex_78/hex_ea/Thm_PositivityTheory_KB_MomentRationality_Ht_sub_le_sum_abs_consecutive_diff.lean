-- Prove2me | Theorems.hex_78.hex_ea.Thm_PositivityTheory_KB_MomentRationality_Ht_sub_le_sum_abs_consecutive_diff
-- name    : PositivityTheory.KB.MomentRationality.Ht.sub_le_sum_abs_consecutive_diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:00.393805+00:00
-- url     : https://prove2.me/theorems/78ea9cef-9ee6-5c7d-9f09-8d72a9d378de
-- title:
--   Ht: sub le sum abs consecutive diff
-- statement:
--   The Ht construction uses the sub le sum abs consecutive diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L77-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/SubLeSumAbsConsecutiveDiff.lean#L77-L125

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht

theorem PositivityTheory.KB.MomentRationality.Ht.sub_le_sum_abs_consecutive_diff {N : ℕ} (s : Fin N → ℝ) (i j : Fin N) :
    s i - s j ≤ ∑ a : Fin N, ∑ b : Fin N, if (b : ℕ) = a + 1 then |s a - s b| else 0 := by sorry
