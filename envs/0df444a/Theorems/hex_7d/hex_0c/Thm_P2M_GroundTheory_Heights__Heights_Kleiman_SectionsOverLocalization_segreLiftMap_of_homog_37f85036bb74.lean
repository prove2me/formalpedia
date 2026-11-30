-- Prove2me | Theorems.hex_7d.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_homog_37f85036bb74
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_homog_37f85036bb74
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:39.229136+00:00
-- url     : https://prove2.me/theorems/7d0cb211-aa70-4b2c-a5e9-1edc37bfede4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map of homog 37f85036bb74: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map of ho
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map of homog 37f85036bb74 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map of homog 37f85036bb74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L87-L95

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
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_homog_37f85036bb74 (W : Ideal (MRing ι R)) {f : MRing (segreIdx ι) R} {m₀ : ℕ}
    (hf : IsWeightedHomogeneous (segreTDeg ι) f m₀) :
    segreLiftMap ι R W f =
      Polynomial.X ^ m₀ * Polynomial.C (Ideal.Quotient.mk W (segreFlat ι R f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreLiftMap_of_homog» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_homog_37f85036bb74
