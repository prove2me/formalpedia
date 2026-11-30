-- Prove2me | Theorems.hex_cb.hex_7f.Thm_ReciprocityTheory_L2DbarEstimates_C_rotAbout_sub
-- name    : ReciprocityTheory.L2DbarEstimates.C.rotAbout_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:34:13.139113+00:00
-- url     : https://prove2.me/theorems/cb7f314e-c720-4e15-9478-99c050b07662
-- title:
--   C: rot About sub
-- statement:
--   The C construction uses the rot About sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MeasurableEmbeddingRotAbout.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MeasurableEmbeddingRotAbout.lean#L10-L12

import Definitions.hex_6e.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Circle
import Definitions.hex_7f.hex_89.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MeasurableEmbeddingRotAbout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

theorem ReciprocityTheory.L2DbarEstimates.C.rotAbout_sub {n : ℕ} (c : V n) {a : ℂ} (ha : ‖a‖ = 1) (z : V n) :
    ‖rotAbout c a z - c‖ = ‖z - c‖ := by sorry
