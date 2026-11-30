-- Prove2me | Theorems.hex_ba.hex_95.Thm_GlobalTheory_sum_log_div_sq_primes_tail
-- name    : GlobalTheory.sum_log_div_sq_primes_tail
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:45:50.747619+00:00
-- url     : https://prove2.me/theorems/ba95a788-63ff-53ef-8500-9fd0a7ad3138
-- title:
--   Global Theory: sum log div sq primes tail
-- statement:
--   The Global Theory construction uses the sum log div sq primes tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSqPrimesTail.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSqPrimesTail.lean#L68-L75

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

theorem GlobalTheory.sum_log_div_sq_primes_tail : ∀ (B : ℝ) (n : ℕ), 1 ≤ B →
    ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)),
      Real.log p / (p : ℝ) ^ 2 ≤ 4 * Real.log 4 / B := by sorry
