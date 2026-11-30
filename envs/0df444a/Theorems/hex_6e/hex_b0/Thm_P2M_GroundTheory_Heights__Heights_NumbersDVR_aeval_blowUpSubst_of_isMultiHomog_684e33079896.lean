-- Prove2me | Theorems.hex_6e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_of_isMultiHomog_684e33079896
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_of_isMultiHomog_684e33079896
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:04:57.350291+00:00
-- url     : https://prove2.me/theorems/6eb0fd8a-bd2f-55db-b8a9-598dea6d4d38
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst of is Multi Homog 684e33079896: P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst of is Multi Homog 684e33079896
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst of is Multi Homog 684e33079896 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst of is Multi Homog 684e33079896 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingIso.lean#L71-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingIso.lean#L71-L100

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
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
variable {K : Type*} [DecidableEq K] {ι : K → Type} {J : Type} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_of_isMultiHomog_684e33079896 (P : Ideal (MRing ι R)) (u : J → MRing ι R)
    {F : MRing (extIdx ι J) R} {b : Option K → ℕ} (hF : IsMultiHomog F b) :
    aeval (blowUpSubst P u) F = Polynomial.C (blowUpEval P u F) * Polynomial.X ^ (b none) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«aeval_blowUpSubst_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_of_isMultiHomog_684e33079896
