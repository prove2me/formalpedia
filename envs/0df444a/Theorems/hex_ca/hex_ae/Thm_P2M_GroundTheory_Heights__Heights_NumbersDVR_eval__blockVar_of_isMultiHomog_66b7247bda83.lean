-- Prove2me | Theorems.hex_ca.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_of_isMultiHomog_66b7247bda83
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_of_isMultiHomog_66b7247bda83
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:13:17.327135+00:00
-- url     : https://prove2.me/theorems/caae9df1-08e7-5196-9b1a-e41e09f51366
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var of is Multi Homog 66b7247bda83: P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var of is Multi Homog 66b7247bda83
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var of is Multi Homog 66b7247bda83 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var of is Multi Homog 66b7247bda83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L42-L51

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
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
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} {R T : Type*} [CommRing R] [CommRing T]
variable {κ : Type*} [CommRing κ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_of_isMultiHomog_66b7247bda83 (g : R →+* κ) (c : (Σ k, ι k) → κ) {F : MRing ι R} {b : K → ℕ}
    (hF : IsMultiHomog F b) :
    eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s)) F =
      monomial (Finsupp.equivFunOnFinite.symm b) (eval₂ g c F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«eval₂_blockVar_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_of_isMultiHomog_66b7247bda83
