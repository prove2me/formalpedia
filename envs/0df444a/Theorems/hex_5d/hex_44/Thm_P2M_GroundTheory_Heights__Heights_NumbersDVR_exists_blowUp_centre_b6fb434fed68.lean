-- Prove2me | Theorems.hex_5d.hex_44.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_blowUp_centre_b6fb434fed68
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_blowUp_centre_b6fb434fed68
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:08.800524+00:00
-- url     : https://prove2.me/theorems/5d44849e-7558-5fe3-a8a1-a750fb8998a9
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR exists blow Up centre b6fb434fed68: P2 M Ground Theory Heights  Heights Numbers DVR exists blow Up centre b6fb434fed68
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR exists blow Up centre b6fb434fed68 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR exists blow Up centre b6fb434fed68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L90-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L90-L266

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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {J : Type} [Fintype J] {O : Type u} [CommRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_blowUp_centre_b6fb434fed68 (P W : Ideal (MRing ι O)) [P.IsPrime] (hPh : IsMultiHomogIdeal P)
    (hW : W.IsPrime) (hPW : P ≤ W) (hWrel : IsRelevant W) (N : K → ℕ) (u : J → MRing ι O)
    (hu : ∀ j, IsMultiHomog (u j) N) (hu' : ∃ j, u j ∉ P)
    (V : ValuationSubring (FractionRing (MRing ι O ⧸ P))) (hAV : homLocRing P W ≤ V.toSubring) :
    ∃ W' : Ideal (MRing (extIdx ι J) O),
      W'.IsPrime ∧ IsMultiHomogIdeal W' ∧ IsRelevant W' ∧ blowUpOf P u ≤ W' ∧
        W'.comap (liftForm (ι := ι) (J := J) (R := O)) ≤ W ∧ blowUpLocRing P u W' ≤ V.toSubring := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«exists_blowUp_centre» := P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_blowUp_centre_b6fb434fed68
