-- Prove2me | Theorems.hex_ab.hex_e8.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_glint_of_cong
-- name    : GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.glint_of_cong
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:55:08.192533+00:00
-- url     : https://prove2.me/theorems/abe89699-1532-5805-8131-ac2f83ca1136
-- title:
--   mem integral GLAt Prime of congruent one mod pow: glint of cong
-- statement:
--   The mem integral GLAt Prime of congruent one mod pow construction uses the glint of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L58-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L58-L79

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLAtPrimeOfCongruentOneModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.glint_of_cong {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (d : ℕ) (g : Sp E n ≃ₗ[E] Sp E n)
    (hg : ∀ a b, IntAt P (((qOf P : E) ^ d)⁻¹ *
      (LinearMap.toMatrix' g.toLinearMap a b - (1 : Matrix (Fin n) (Fin n) E) a b)))
    (hg' : ∀ a b, IntAt P (((qOf P : E) ^ d)⁻¹ *
      (LinearMap.toMatrix' g.symm.toLinearMap a b - (1 : Matrix (Fin n) (Fin n) E) a b))) :
    g ∈ GLint E n P ∧ ∀ w ∈ stdAt E n P, ((qOf P : E) ^ d)⁻¹ • (g w - w) ∈ stdAt E n P := by sorry
