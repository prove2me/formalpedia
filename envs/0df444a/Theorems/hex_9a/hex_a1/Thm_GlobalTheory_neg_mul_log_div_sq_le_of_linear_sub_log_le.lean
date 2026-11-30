-- Prove2me | Theorems.hex_9a.hex_a1.Thm_GlobalTheory_neg_mul_log_div_sq_le_of_linear_sub_log_le
-- name    : GlobalTheory.neg_mul_log_div_sq_le_of_linear_sub_log_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:30:42.163977+00:00
-- url     : https://prove2.me/theorems/9aa1954f-a2fe-4e0b-9a2a-32be7b55ee38
-- title:
--   Global Theory: neg mul log div sq le of linear sub log le
-- statement:
--   The Global Theory construction uses the neg mul log div sq le of linear sub log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLogRatioHalf.lean#L6-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerBoundLogRatioHalf.lean#L6-L39

import Mathlib
import Definitions.hex_13.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSubLogLowerBoundShifted
import Definitions.hex_93.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.neg_mul_log_div_sq_le_of_linear_sub_log_le :
    ∀ C : ℝ, ∃ C' : ℝ, ∀ B t x h : ℝ, 2 ≤ B → 0 < t → t ≤ 1 / 2 → 0 ≤ x →
      t / 4 * x - C * Real.log (2 + x) - C * Real.log B - C ≤ h →
        -(C' * Real.log (B / t ^ 2)) ≤ h := by sorry
