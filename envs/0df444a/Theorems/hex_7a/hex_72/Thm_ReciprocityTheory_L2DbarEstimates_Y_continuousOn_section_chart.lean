-- Prove2me | Theorems.hex_7a.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_Y_continuousOn_section_chart
-- name    : ReciprocityTheory.L2DbarEstimates.Y.continuousOn_section_chart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T16:20:32.255061+00:00
-- url     : https://prove2.me/theorems/7a72b6ee-e570-4660-8707-4df5428b3615
-- title:
--   Y: continuous On section chart
-- statement:
--   The Y construction uses the continuous On section chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/BStepA.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/BStepA.lean#L103-L111

import Definitions.hex_aa.hex_12.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLoc
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_BStepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal
noncomputable section
universe u
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La)

theorem ReciprocityTheory.L2DbarEstimates.Y.continuousOn_section_chart {la : La} {a : ι → Y → ℂ} (ha : A.IsSec la a) (i : ι) :
    ContinuousOn (a i) (A.chart i).source := by sorry
