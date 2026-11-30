-- Prove2me | Theorems.hex_90.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_5c3be0c3073f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_5c3be0c3073f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:35.361208+00:00
-- url     : https://prove2.me/theorems/90d34c89-850f-4b5a-a52a-fe1b957a0383
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Join 5c3be0c3073f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Join 5c3b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Join 5c3be0c3073f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sec Over segre Join 5c3be0c3073f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L156-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSegreBase.lean#L156-L168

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_5c3be0c3073f (β : K → ℤ) : secOver S (segreJoin y) (pullDeg β) = secOver S y β := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«secOver_segreJoin» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_segreJoin_5c3be0c3073f
