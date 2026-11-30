-- Prove2me | Theorems.hex_6a.hex_88.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_regChartData_continuousOn_r_dd95a88779f0
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_regChartData_continuousOn_r_dd95a88779f0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:39.817151+00:00
-- url     : https://prove2.me/theorems/6a88c40b-7707-5442-96dd-61622d5c9446
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit reg Chart Data continuous On r dd95a88779f0: P2 M Ground Theory Heights  Heights Analytic Limit reg Chart Data continuous On r dd95a88779f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit reg Chart Data continuous On r dd95a88779f0 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit reg Chart Data continuous On r dd95a88779f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLogSmooth.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLogSmooth.lean#L19-L43

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_regChartData_continuousOn_r_dd95a88779f0 (R : RegChartData A) : ContinuousOn R.r R.Yo := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«regChartData_continuousOn_r» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_regChartData_continuousOn_r_dd95a88779f0
