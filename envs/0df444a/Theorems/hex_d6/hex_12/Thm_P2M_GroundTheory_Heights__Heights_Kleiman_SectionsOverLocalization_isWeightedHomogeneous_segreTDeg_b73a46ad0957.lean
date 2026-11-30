-- Prove2me | Theorems.hex_d6.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreTDeg_b73a46ad0957
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreTDeg_b73a46ad0957
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:43.337036+00:00
-- url     : https://prove2.me/theorems/d612e32b-9947-4baf-b8f0-8c23e4aafcc0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre TDeg b73a46ad0957: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weight
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre TDeg b73a46ad0957 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre TDeg b73a46ad0957 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L99-L102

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreTDeg_b73a46ad0957 {f : MRing (segreIdx ι) R} {M : Unit ⊕ K → ℕ}
    (hf : IsWeightedHomogeneous (blockWeight (segreIdx ι)) f M) :
    IsWeightedHomogeneous (segreTDeg ι) f (M (Sum.inl ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isWeightedHomogeneous_segreTDeg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreTDeg_b73a46ad0957
