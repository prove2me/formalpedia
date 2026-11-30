-- Prove2me | Theorems.hex_c0.hex_ac.Thm_GlobalTheory_T_coeff_mem_of_sum_mul_pow_mem_of_valuation_zpow
-- name    : GlobalTheory.T.coeff_mem_of_sum_mul_pow_mem_of_valuation_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:16:09.598416+00:00
-- url     : https://prove2.me/theorems/c0ac709f-dcf2-4de6-a8b8-bbab5f6ea631
-- title:
--   T: coeff mem of sum mul pow mem of valuation zpow
-- statement:
--   The T construction uses the coeff mem of sum mul pow mem of valuation zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemOfSumMulPowMemOfValuationZpowStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemOfSumMulPowMemOfValuationZpowStatement.lean#L5-L6

import Mathlib
import Definitions.hex_8d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfSumMulPowMemOfValuationZpow
import Mathlib
import Definitions.hex_18.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfSumMulPowMemOfValuationZpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_mem_of_sum_mul_pow_mem_of_valuation_zpow : ∀ (Ω : Type) [Field Ω] (A : ValuationSubring Ω) (N : ℕ) (π ℓ : Ω) (c : ℕ → Ω), 0 < N → ℓ ≠ 0 → A.valuation ℓ < 1 → A.valuation π ^ N = A.valuation ℓ → (∀ i < N, c i ≠ 0 → ∃ k : ℤ, A.valuation (c i) = A.valuation ℓ ^ k) → (∑ i ∈ Finset.range N, c i * π ^ i) ∈ A → ∀ i < N, c i ∈ A := by sorry
