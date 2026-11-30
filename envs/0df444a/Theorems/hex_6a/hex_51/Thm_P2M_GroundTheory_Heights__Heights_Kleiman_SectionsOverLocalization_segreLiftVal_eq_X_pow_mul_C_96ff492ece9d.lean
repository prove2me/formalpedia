-- Prove2me | Theorems.hex_6a.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_X_pow_mul_C_96ff492ece9d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_X_pow_mul_C_96ff492ece9d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:39.433724+00:00
-- url     : https://prove2.me/theorems/6a518e9c-d85d-5515-b4b6-f58e240b84dc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Val eq X pow mul C 96ff492ece9d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Val
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Val eq X pow mul C 96ff492ece9d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Val eq X pow mul C 96ff492ece9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L71-L74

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_X_pow_mul_C_96ff492ece9d (W : Ideal (MRing ι R)) (v : Σ k, segreIdx ι k) :
    segreLiftVal ι R W v =
      Polynomial.X ^ segreTDeg ι v * Polynomial.C (Ideal.Quotient.mk W (segreFlatVal ι R v)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreLiftVal_eq_X_pow_mul_C» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_X_pow_mul_C_96ff492ece9d
