-- Prove2me | Theorems.hex_d6.hex_58.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_component_36b74d618c69
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_component_36b74d618c69
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:03.051173+00:00
-- url     : https://prove2.me/theorems/d658e3a8-37a5-5ee2-b8bb-f4ba4e4f5c44
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var component 36b74d618c69: P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var component 36b74d618c69
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var component 36b74d618c69 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var component 36b74d618c69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L53-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L53-L72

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_component_36b74d618c69 (g : R →+* κ) (c : (Σ k, ι k) → κ) (F : MRing ι R) (b : K → ℕ) :
    eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s))
        (weightedHomogeneousComponent (blockWeight ι) b F) =
      monomial (Finsupp.equivFunOnFinite.symm b)
        (coeff (Finsupp.equivFunOnFinite.symm b)
          (eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s)) F)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«eval₂_blockVar_component» := P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_component_36b74d618c69
