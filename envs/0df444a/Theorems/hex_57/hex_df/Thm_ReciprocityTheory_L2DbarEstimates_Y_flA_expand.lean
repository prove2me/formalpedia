-- Prove2me | Theorems.hex_57.hex_df.Thm_ReciprocityTheory_L2DbarEstimates_Y_flA_expand
-- name    : ReciprocityTheory.L2DbarEstimates.Y.flA_expand
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:32:49.344393+00:00
-- url     : https://prove2.me/theorems/57dfee3e-85ac-4158-9c4e-ebcd2ad3cba0
-- title:
--   Y: fl A expand
-- statement:
--   The Y construction uses the fl A expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/FlatLocA.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/FlatLocA.lean#L15-L17

import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ComplexConjugate Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
noncomputable section
variable {n : ℕ}

theorem ReciprocityTheory.L2DbarEstimates.Y.flA_expand (w : V n) : w = ∑ j, w j • bas n j := by sorry
