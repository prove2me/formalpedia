-- Prove2me | Theorems.hex_d2.hex_e9.Thm_GlobalTheory_T_exists_generator_pow_prime_one_mod_modulus
-- name    : GlobalTheory.T.exists_generator_pow_prime_one_mod_modulus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:14.024399+00:00
-- url     : https://prove2.me/theorems/d2e943bf-e8a1-5c0a-93d7-19cdab61e68c
-- title:
--   T: exists generator pow prime one mod modulus
-- statement:
--   The T construction uses the exists generator pow prime one mod modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGeneratorPowPrimeOneModModulusStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGeneratorPowPrimeOneModModulusStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ec.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulus
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_a1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_generator_pow_prime_one_mod_modulus : ∀ (L : Type) [Field L] [NumberField L] (𝔮 : Ideal (𝓞 L)) (h : ℕ), 𝔮 ≠ ⊥ → (∀ I : Ideal (𝓞 L), I ≠ ⊥ → IsCoprime I 𝔮 → ∃ α β : 𝓞 L, RayPair 𝔮 α β ∧ I ^ h * Ideal.span {β} = Ideal.span {α}) → ∀ v : HeightOneSpectrum (𝓞 L), ∃ k : Lˣ, FractionalIdeal.spanSingleton (𝓞 L)⁰ (k : L) = (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ h ∧ ∀ w : HeightOneSpectrum (𝓞 L), w ≠ v → w.asIdeal ∣ 𝔮 → w.valuation L ((k : L) - 1) < 1 := by sorry
