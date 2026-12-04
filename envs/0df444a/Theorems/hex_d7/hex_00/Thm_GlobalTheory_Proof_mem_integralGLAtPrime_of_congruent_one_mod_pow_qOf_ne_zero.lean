-- Prove2me | Theorems.hex_d7.hex_00.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_qOf_ne_zero
-- name    : GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.qOf_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:40:29.811648+00:00
-- url     : https://prove2.me/theorems/d7008e8c-38c3-55bf-8b9d-92f5bfda644c
-- title:
--   mem integral GLAt Prime of congruent one mod pow: q Of ne zero
-- statement:
--   The mem integral GLAt Prime of congruent one mod pow construction uses the q Of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L30-L32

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

theorem GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.qOf_ne_zero (P : HeightOneSpectrum (𝓞 E)) : (qOf P : E) ≠ 0 := by sorry
