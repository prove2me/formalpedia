-- Prove2me | Theorems.hex_55.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreFlat_ef4a10e06c5f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreFlat_ef4a10e06c5f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:52.730969+00:00
-- url     : https://prove2.me/theorems/5523ab8b-37c5-5a81-8906-122a904af109
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre Flat ef4a10e06c5f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weight
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre Flat ef4a10e06c5f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre Flat ef4a10e06c5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L117-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L117-L131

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
variable (R : Type*) [CommRing R]
variable {ι R}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreFlat_ef4a10e06c5f {f : MRing (segreIdx ι) R} {M : Unit ⊕ K → ℕ}
    (hf : IsWeightedHomogeneous (blockWeight (segreIdx ι)) f M) :
    IsWeightedHomogeneous (blockWeight ι) (segreFlat ι R f) (segreDegMap M) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isWeightedHomogeneous_segreFlat» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreFlat_ef4a10e06c5f
