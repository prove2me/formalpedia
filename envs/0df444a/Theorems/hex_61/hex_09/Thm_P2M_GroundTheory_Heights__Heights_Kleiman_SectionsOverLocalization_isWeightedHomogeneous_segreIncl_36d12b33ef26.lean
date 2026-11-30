-- Prove2me | Theorems.hex_61.hex_09.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreIncl_36d12b33ef26
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreIncl_36d12b33ef26
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:52.517938+00:00
-- url     : https://prove2.me/theorems/61090a2f-9e74-5ec6-966e-304d10f92558
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre Incl 36d12b33ef26: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weight
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre Incl 36d12b33ef26 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Weighted Homogeneous segre Incl 36d12b33ef26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L142-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L142-L162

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreIncl_36d12b33ef26 {p : MRing ι R} {m : K → ℕ}
    (hp : IsWeightedHomogeneous (blockWeight ι) p m) :
    IsWeightedHomogeneous (blockWeight (segreIdx ι)) (segreIncl ι R p) (Sum.elim (fun _ => 0) m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isWeightedHomogeneous_segreIncl» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreIncl_36d12b33ef26
