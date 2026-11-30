-- Prove2me | Theorems.hex_57.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_twist_7bc8e00b6163
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_twist_7bc8e00b6163
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:15.985866+00:00
-- url     : https://prove2.me/theorems/57448127-57c8-5d15-88fc-3c194121277f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Join twist 7bc8e00b6163: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Joi
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Join twist 7bc8e00b6163 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Join twist 7bc8e00b6163 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubalgebraOfInvMem.lean#L43-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubalgebraOfInvMem.lean#L43-L71

import Mathlib
import Definitions.hex_70.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailSide
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_a7.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubalgebraOfInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (pullDeg baseDeg)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_twist_7bc8e00b6163 (β : K → ℤ) (n : ℤ) :
    secOver S (segreJoin y) (pullDeg β + n • baseDeg (Sum.inl ())) = secOver S y (β + fun _ => n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«secOver_segreJoin_twist» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_twist_7bc8e00b6163
