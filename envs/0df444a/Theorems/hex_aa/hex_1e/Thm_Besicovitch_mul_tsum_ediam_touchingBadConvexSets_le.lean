-- Prove2me | Theorems.hex_aa.hex_1e.Thm_Besicovitch_mul_tsum_ediam_touchingBadConvexSets_le
-- name    : Besicovitch.mul_tsum_ediam_touchingBadConvexSets_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:28.314712+00:00
-- url     : https://prove2.me/theorems/aa1e06ea-6ad8-567b-aa7e-372fee5f081d
-- title:
--   Besicovitch: mul tsum ediam touching Bad Convex Sets le
-- statement:
--   The selected holes touching the local continuum charge only the doubled ball.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexLocalization.lean#L76-L103
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexLocalization.lean#L76-L103

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

theorem Besicovitch.mul_tsum_ediam_touchingBadConvexSets_le
    {mu : MeasureTheory.Measure E}
    {F : Set E} (hF : MeasurableSet F)
    {alpha : ℝ} (halpha : 0 < alpha) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    {C : Set E} {z : E} {rho : ℝ}
    (hz : ∀ V : chosen, z ∉ diameterThickening 7 (V : Set E))
    (hC : C ⊆ Metric.closedBall z rho) :
    ENNReal.ofReal alpha *
        ∑' V : touchingBadConvexSets 3 chosen C,
          Metric.ediam (V : Set E) ≤
      mu (Metric.ball z (2 * rho) \ F) := by sorry
