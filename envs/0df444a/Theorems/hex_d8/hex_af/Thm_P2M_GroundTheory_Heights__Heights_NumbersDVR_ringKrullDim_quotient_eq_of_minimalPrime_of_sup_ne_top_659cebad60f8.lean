-- Prove2me | Theorems.hex_d8.hex_af.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ringKrullDim_quotient_eq_of_minimalPrime_of_sup_ne_top_659cebad60f8
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_ringKrullDim_quotient_eq_of_minimalPrime_of_sup_ne_top_659cebad60f8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:52.143107+00:00
-- url     : https://prove2.me/theorems/d8af6f87-ca0d-5d4d-bc20-6f0f13d0bef3
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR ring Krull Dim quotient eq of minimal Prime of sup ne top 659cebad60f8: P2 M Ground Theory Heights  Heights Numbers DVR ring Krull Dim quotient eq of mi
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR ring Krull Dim quotient eq of minimal Prime of sup ne top 659cebad60f8 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR ring Krull Dim quotient eq of minimal Prime of sup ne top 659cebad60f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHorizontalComponentModel.lean#L38-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHorizontalComponentModel.lean#L38-L112

import Mathlib
import Definitions.hex_41.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BlowUpPushHypothesesExample
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_d1.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHorizontalComponentModel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_ringKrullDim_quotient_eq_of_minimalPrime_of_sup_ne_top_659cebad60f8 {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {P W : Ideal (MRing ι O)} [P.IsPrime] {f : MRing ι O} (hfP : f ∉ P)
    (hWmin : W ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (hWϖ : W ⊔ Ideal.span {(C ϖ : MRing ι O)} ≠ ⊤) (N : ℕ)
    (hdim : ringKrullDim (MRing ι O ⧸ P) = ((N + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (MRing ι O ⧸ W) = (N : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«ringKrullDim_quotient_eq_of_minimalPrime_of_sup_ne_top» := P2M_GroundTheory_Heights__Heights_NumbersDVR_ringKrullDim_quotient_eq_of_minimalPrime_of_sup_ne_top_659cebad60f8
