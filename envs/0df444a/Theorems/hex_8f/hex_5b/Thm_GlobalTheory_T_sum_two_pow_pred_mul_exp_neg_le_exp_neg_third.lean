-- Prove2me | Theorems.hex_8f.hex_5b.Thm_GlobalTheory_T_sum_two_pow_pred_mul_exp_neg_le_exp_neg_third
-- name    : GlobalTheory.T.sum_two_pow_pred_mul_exp_neg_le_exp_neg_third
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:32:44.025606+00:00
-- url     : https://prove2.me/theorems/8f5b9d14-f34a-58b3-8645-407fea59f31e
-- title:
--   T: sum two pow pred mul exp neg le exp neg third
-- statement:
--   The T construction uses the sum two pow pred mul exp neg le exp neg third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumTwoPowPredMulExpNegLeExpNegThirdStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumTwoPowPredMulExpNegLeExpNegThirdStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumTwoPowPredMulExpNegLeExpNegThird
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumTwoPowPredMulExpNegLeExpNegThirdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_two_pow_pred_mul_exp_neg_le_exp_neg_third : ∀ (q : ℕ) (x : ℝ), 15 ≤ x → ∑ J ∈ Finset.Icc 1 q, (2 : ℝ) ^ (J - 1) * Real.exp (-(1 / 2 * J * x)) ≤ Real.exp (-(1 / 3 * x)) := by sorry
