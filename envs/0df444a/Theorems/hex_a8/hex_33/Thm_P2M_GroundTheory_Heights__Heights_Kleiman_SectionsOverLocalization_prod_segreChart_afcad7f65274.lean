-- Prove2me | Theorems.hex_a8.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_afcad7f65274
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_afcad7f65274
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:25:49.581826+00:00
-- url     : https://prove2.me/theorems/a83321ed-ed5d-54c5-bce7-76addd2453c9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart afcad7f65274: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart afcad7f652
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart afcad7f65274 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart afcad7f65274 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L95-L100

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_afcad7f65274 (d c : ∀ k, ι k) (β : K → ℤ) :
    ∏ k, segreJoin y ⟨k, segreChart d c k⟩ ^ (-pullDeg (K₁ := Unit) β k) =
      ∏ k, y ⟨k, c k⟩ ^ (-β k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_segreChart» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_afcad7f65274
