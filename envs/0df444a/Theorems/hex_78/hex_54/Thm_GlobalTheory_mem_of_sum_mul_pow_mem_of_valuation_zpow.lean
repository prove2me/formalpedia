-- Prove2me | Theorems.hex_78.hex_54.Thm_GlobalTheory_mem_of_sum_mul_pow_mem_of_valuation_zpow
-- name    : GlobalTheory.mem_of_sum_mul_pow_mem_of_valuation_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:41.032596+00:00
-- url     : https://prove2.me/theorems/78549ab4-e8d3-4bc7-83a5-e056baf6373a
-- title:
--   Global Theory: mem of sum mul pow mem of valuation zpow
-- statement:
--   The Global Theory construction uses the mem of sum mul pow mem of valuation zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemOfSumMulPowMemOfValuationZpow.lean#L5-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemOfSumMulPowMemOfValuationZpow.lean#L5-L67

import Mathlib
import Definitions.hex_8d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemOfSumMulPowMemOfValuationZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.mem_of_sum_mul_pow_mem_of_valuation_zpow (Ω : Type) [Field Ω] (A : ValuationSubring Ω)
    (N : ℕ) (π ℓ : Ω) (c : ℕ → Ω) (hN : 0 < N) (hℓ : ℓ ≠ 0)
    (hℓ1 : A.valuation ℓ < 1) (hπ : A.valuation π ^ N = A.valuation ℓ)
    (hc : ∀ i < N, c i ≠ 0 → ∃ k : ℤ, A.valuation (c i) = A.valuation ℓ ^ k)
    (hsum : (∑ i ∈ Finset.range N, c i * π ^ i) ∈ A) : ∀ i < N, c i ∈ A := by sorry
