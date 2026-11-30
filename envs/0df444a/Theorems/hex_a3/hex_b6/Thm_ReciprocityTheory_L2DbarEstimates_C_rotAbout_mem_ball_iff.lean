-- Prove2me | Theorems.hex_a3.hex_b6.Thm_ReciprocityTheory_L2DbarEstimates_C_rotAbout_mem_ball_iff
-- name    : ReciprocityTheory.L2DbarEstimates.C.rotAbout_mem_ball_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:34:20.412867+00:00
-- url     : https://prove2.me/theorems/a3b6e08d-27ad-4f9e-aff8-40a60d14a004
-- title:
--   C: rot About mem ball iff
-- statement:
--   The C construction uses the rot About mem ball iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MeasurableEmbeddingRotAbout.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/MeasurableEmbeddingRotAbout.lean#L14-L16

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

theorem ReciprocityTheory.L2DbarEstimates.C.rotAbout_mem_ball_iff {n : ℕ} (c : V n) {a : ℂ} (ha : ‖a‖ = 1) (R : ℝ) (z : V n) :
    rotAbout c a z ∈ ball c R ↔ z ∈ ball c R := by sorry
