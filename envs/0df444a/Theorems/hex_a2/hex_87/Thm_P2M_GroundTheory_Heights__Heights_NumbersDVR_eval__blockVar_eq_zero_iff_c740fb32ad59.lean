-- Prove2me | Theorems.hex_a2.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_eq_zero_iff_c740fb32ad59
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_eq_zero_iff_c740fb32ad59
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:57.835333+00:00
-- url     : https://prove2.me/theorems/a287a8eb-dcf3-465d-8353-aca94fcec261
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var eq zero iff c740fb32ad59: P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var eq zero iff c740fb32ad59
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var eq zero iff c740fb32ad59 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR eval  block Var eq zero iff c740fb32ad59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L74-L82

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_eq_zero_iff_c740fb32ad59 (g : R →+* κ) (c : (Σ k, ι k) → κ) (F : MRing ι R) :
    eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s)) F = 0 ↔
      ∀ b, eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s))
        (weightedHomogeneousComponent (blockWeight ι) b F) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«eval₂_blockVar_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_eq_zero_iff_c740fb32ad59
