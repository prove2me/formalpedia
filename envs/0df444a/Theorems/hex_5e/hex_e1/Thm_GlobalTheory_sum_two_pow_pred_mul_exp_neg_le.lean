-- Prove2me | Theorems.hex_5e.hex_e1.Thm_GlobalTheory_sum_two_pow_pred_mul_exp_neg_le
-- name    : GlobalTheory.sum_two_pow_pred_mul_exp_neg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:38:52.23021+00:00
-- url     : https://prove2.me/theorems/5ee1015a-db3c-5914-b187-1b26d19c193e
-- title:
--   Global Theory: sum two pow pred mul exp neg le
-- statement:
--   The Global Theory construction uses the sum two pow pred mul exp neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumTwoPowPredMulExpNegLeExpNegThird.lean#L22-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumTwoPowPredMulExpNegLeExpNegThird.lean#L22-L47

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumTwoPowPredMulExpNegLeExpNegThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory

theorem GlobalTheory.sum_two_pow_pred_mul_exp_neg_le :
    ∀ (q : ℕ) (x : ℝ), 15 ≤ x → ∑ J ∈ Finset.Icc 1 q, (2 : ℝ) ^ (J - 1) * Real.exp (-(1 / 2 * J * x)) ≤ Real.exp (-(1 / 3 * x)) := by sorry
