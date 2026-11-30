-- Prove2me | Theorems.hex_a8.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_gradedPiece_segreLift_ffac764de452
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_gradedPiece_segreLift_ffac764de452
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:48.267732+00:00
-- url     : https://prove2.me/theorems/a850d6d5-53c2-59ba-871c-bcb16b487253
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank graded Piece segre Lift ffac764de452: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank grad
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank graded Piece segre Lift ffac764de452 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization finrank graded Piece segre Lift ffac764de452 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L255-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L255-L275

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (F : Type*) [Field F]
variable {ι}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_gradedPiece_segreLift_ffac764de452 (W : Ideal (MRing ι F)) (m₀ : ℕ) (m : K → ℕ) :
    Module.finrank F (gradedPiece (segreLift ι F W) (Sum.elim (fun _ => m₀) m)) =
      Module.finrank F (gradedPiece W (m + fun _ => m₀)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«finrank_gradedPiece_segreLift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_finrank_gradedPiece_segreLift_ffac764de452
