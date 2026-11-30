-- Prove2me | Theorems.hex_ac.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing__33c9c9c51034
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing__33c9c9c51034
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:33:39.553447+00:00
-- url     : https://prove2.me/theorems/acdd9d8a-d4c1-59e6-b2cc-03ac031c114c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair Ring  33c9c9c51034: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair Ring  33c9c9c51034 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pair Ring  33c9c9c51034 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L404-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L404-L409

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing__33c9c9c51034 {i' : Fin (N' + 1)} (hi' : x' i' ≠ 0) (i : Fin (N + 1)) :
    Kleiman.chartRing S x' (Kleiman.singleChart hi') ≤ pairRing S x' x i' i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartRing_le_pairRing'» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing__33c9c9c51034
