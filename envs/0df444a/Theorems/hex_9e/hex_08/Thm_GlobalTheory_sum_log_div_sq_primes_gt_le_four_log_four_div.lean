-- Prove2me | Theorems.hex_9e.hex_08.Thm_GlobalTheory_sum_log_div_sq_primes_gt_le_four_log_four_div
-- name    : GlobalTheory.sum_log_div_sq_primes_gt_le_four_log_four_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:18.681802+00:00
-- url     : https://prove2.me/theorems/9e0839db-a2b8-44c3-9766-e8791bcee188
-- title:
--   Global Theory: sum log div sq primes gt le four log four div
-- statement:
--   The Global Theory construction uses the sum log div sq primes gt le four log four div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSqPrimesTail.lean#L33-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSqPrimesTail.lean#L33-L66

import Mathlib
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.sum_log_div_sq_primes_gt_le_four_log_four_div (k : ℕ) : ∀ (B : ℝ) (n : ℕ), 1 ≤ B → (n : ℝ) ≤ B * 2 ^ k →
    ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)),
      Real.log p / (p : ℝ) ^ 2 ≤ 4 * Real.log 4 / B := by sorry
