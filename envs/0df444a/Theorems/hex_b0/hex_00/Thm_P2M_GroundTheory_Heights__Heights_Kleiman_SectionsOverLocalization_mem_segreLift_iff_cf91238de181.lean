-- Prove2me | Theorems.hex_b0.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_segreLift_iff_cf91238de181
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_segreLift_iff_cf91238de181
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:36:54.785379+00:00
-- url     : https://prove2.me/theorems/b00017c6-6d0c-56ee-83c1-422363c0b618
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem segre Lift iff cf91238de181: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem segre Lift iff cf9123
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem segre Lift iff cf91238de181 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem segre Lift iff cf91238de181 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L104-L110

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_segreLift_iff_cf91238de181 (W : Ideal (MRing ι R)) {f : MRing (segreIdx ι) R} {M : Unit ⊕ K → ℕ}
    (hf : IsWeightedHomogeneous (blockWeight (segreIdx ι)) f M) :
    f ∈ segreLift ι R W ↔ segreFlat ι R f ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_segreLift_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_segreLift_iff_cf91238de181
