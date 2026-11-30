-- Prove2me | Theorems.hex_93.hex_97.Thm_GlobalTheory_T_sum_log_prime_div_pred_bound
-- name    : GlobalTheory.T.sum_log_prime_div_pred_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:48:16.634258+00:00
-- url     : https://prove2.me/theorems/93975288-8bee-5a9b-8917-78b19f393f3b
-- title:
--   T: sum log prime div pred bound
-- statement:
--   The T construction uses the sum log prime div pred bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogPrimeDivPredBoundStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogPrimeDivPredBoundStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredBound
import Mathlib
import Definitions.hex_ee.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_log_prime_div_pred_bound : ∀ (B : ℕ) (bad S : Finset ℕ), 128 ≤ B → bad.card ≤ B → (∀ p ∈ S, p.Prime ∧ (p ≤ B ∨ p ∈ bad)) → ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ 3 * Real.log B + 1 := by sorry
