-- Prove2me | Theorems.hex_94.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_or_eq_of_le_mem_minimalPrimes_sup_span_8f1e988446e9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_or_eq_of_le_mem_minimalPrimes_sup_span_8f1e988446e9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:34:50.572201+00:00
-- url     : https://prove2.me/theorems/94d07b3b-7240-52a6-8d1c-b086d39f05c9
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR prime eq or eq of le mem minimal Primes sup span 8f1e988446e9: P2 M Ground Theory Heights  Heights Numbers DVR prime eq or eq of le mem minimal Primes s
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR prime eq or eq of le mem minimal Primes sup span 8f1e988446e9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR prime eq or eq of le mem minimal Primes sup span 8f1e988446e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFamilyFinite.lean#L16-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFamilyFinite.lean#L16-L45

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_32.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFamilyFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_or_eq_of_le_mem_minimalPrimes_sup_span_8f1e988446e9 {A : Type*} [CommRing A] [IsNoetherianRing A]
    {P W Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime) {x : A}
    (hW : W ∈ (P ⊔ Ideal.span {x}).minimalPrimes) (hPQ : P ≤ Q) (hQW : Q ≤ W) : Q = P ∨ Q = W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«prime_eq_or_eq_of_le_mem_minimalPrimes_sup_span» := P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_or_eq_of_le_mem_minimalPrimes_sup_span_8f1e988446e9
