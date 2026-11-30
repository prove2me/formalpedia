-- Prove2me | Theorems.hex_90.hex_a7.Thm_GlobalTheory_exists_generator_valuation_prime_dvd_pow_sub_of_finite_padicInt
-- name    : GlobalTheory.exists_generator_valuation_prime_dvd_pow_sub_of_finite_padicInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:16.138799+00:00
-- url     : https://prove2.me/theorems/90a7d06a-0f32-5e82-97d7-e8a8cf482f43
-- title:
--   Global Theory: exists generator valuation prime dvd pow sub of finite padic Int
-- statement:
--   The Global Theory construction uses the exists generator valuation prime dvd pow sub of finite padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorValuationPrimeDvdPowSubOfFinitePa.lean#L5-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorValuationPrimeDvdPowSubOfFinitePa.lean#L5-L96

import Mathlib
import Definitions.hex_c0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorValuationPrimeDvdPowSubOfFinitePa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_generator_valuation_prime_dvd_pow_sub_of_finite_padicInt :
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℤ_[p] Ω], Function.Injective (algebraMap ℤ_[p] Ω) →
  ∀ v : Valuation Ω NNReal, (∀ x : Ω, IsIntegral ℤ_[p] x → v x ≤ 1) → v (p : Ω) < 1 →
  ∀ R : Subalgebra ℤ_[p] Ω, Module.Finite ℤ_[p] R → IsPrincipalIdealRing R →
  ∃ π ∈ R, π ≠ 0 ∧ v π < 1 ∧ (p : Ω) / π ∈ R ∧ ∃ f : ℕ, 0 < f ∧ ∀ t ∈ R, (t ^ p ^ f - t) / π ∈ R := by sorry
