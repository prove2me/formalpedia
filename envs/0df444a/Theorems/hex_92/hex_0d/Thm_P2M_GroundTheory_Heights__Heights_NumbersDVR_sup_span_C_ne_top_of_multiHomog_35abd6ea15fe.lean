-- Prove2me | Theorems.hex_92.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_sup_span_C_ne_top_of_multiHomog_35abd6ea15fe
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_sup_span_C_ne_top_of_multiHomog_35abd6ea15fe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:38.376707+00:00
-- url     : https://prove2.me/theorems/920df15d-3dea-41ad-b635-82ff3778e1df
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR sup span C ne top of multi Homog 35abd6ea15fe: P2 M Ground Theory Heights  Heights Numbers DVR sup span C ne top of multi Homog 35abd6ea15fe
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR sup span C ne top of multi Homog 35abd6ea15fe construction uses the P2 M Ground Theory Heights  Heights Numbers DVR sup span C ne top of multi Homog 35abd6ea15fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHorizontalComponentModel.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PHorizontalComponentModel.lean#L16-L36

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_sup_span_C_ne_top_of_multiHomog_35abd6ea15fe {O : Type*} [CommRing O] {K : Type} [DecidableEq K]
    (ι : K → Type) {W : Ideal (MRing ι O)} (hW : IsMultiHomogIdeal W)
    (h0 : W.comap (C : O →+* MRing ι O) = ⊥) {ϖ : O} (hϖ : ¬ IsUnit ϖ) :
    W ⊔ Ideal.span {(C ϖ : MRing ι O)} ≠ ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«sup_span_C_ne_top_of_multiHomog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_sup_span_C_ne_top_of_multiHomog_35abd6ea15fe
