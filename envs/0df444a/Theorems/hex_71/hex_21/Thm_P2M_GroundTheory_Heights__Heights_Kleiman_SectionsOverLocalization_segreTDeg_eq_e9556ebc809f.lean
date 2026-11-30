-- Prove2me | Theorems.hex_71.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreTDeg_eq_e9556ebc809f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreTDeg_eq_e9556ebc809f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:25.389263+00:00
-- url     : https://prove2.me/theorems/7121e7cd-f51f-4209-b099-6f06ee967ba9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre TDeg eq e9556ebc809f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre TDeg eq e9556ebc809f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre TDeg eq e9556ebc809f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre TDeg eq e9556ebc809f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L61-L63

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreTDeg_eq_e9556ebc809f (v : Σ k, segreIdx ι k) :
    segreTDeg ι v = blockWeight (segreIdx ι) v (Sum.inl ()) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreTDeg_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreTDeg_eq_e9556ebc809f
