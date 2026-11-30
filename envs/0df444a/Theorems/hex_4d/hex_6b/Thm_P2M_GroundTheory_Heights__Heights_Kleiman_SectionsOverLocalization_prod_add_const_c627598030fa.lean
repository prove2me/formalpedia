-- Prove2me | Theorems.hex_4d.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_add_const_c627598030fa
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_add_const_c627598030fa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:08.003972+00:00
-- url     : https://prove2.me/theorems/4d6b7aa4-1715-43f7-90ee-e88be5829af6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod add const c627598030fa: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod add const c627598030fa
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod add const c627598030fa construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod add const c627598030fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubalgebraOfInvMem.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubalgebraOfInvMem.lean#L36-L41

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
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_add_const_c627598030fa (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (β : K → ℤ) (n : ℤ) :
    ∏ k, y ⟨k, c k⟩ ^ (-(β + fun _ => n : K → ℤ) k) = segreVec y c ^ (-n) * ∏ k, y ⟨k, c k⟩ ^ (-β k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_add_const» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_add_const_c627598030fa
