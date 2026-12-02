-- Prove2me | Theorems.hex_53.hex_3f.Thm_Besicovitch_tsum_ediam_touchingBadConvexSets_lt_ediam
-- name    : Besicovitch.tsum_ediam_touchingBadConvexSets_lt_ediam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:49.652273+00:00
-- url     : https://prove2.me/theorems/533f431b-6e44-520d-bad7-3223d7f0a4c2
-- title:
--   Besicovitch: tsum ediam touching Bad Convex Sets lt ediam
-- statement:
--   The three-diameter enlargements touching the local continuum have total diameter smaller than
--   the continuum itself.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexLocalization.lean#L107-L149
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexLocalization.lean#L107-L149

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

theorem Besicovitch.tsum_ediam_touchingBadConvexSets_lt_ediam
    {mu : MeasureTheory.Measure E}
    {F : Set E} (hF : MeasurableSet F)
    {alpha sigma : ℝ} (halpha : 0 < alpha) (hsigma : 0 < sigma)
    {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hcountable : chosen.Countable) (hdisjoint : chosen.PairwiseDisjoint id)
    {C : Set E} {z : E} {rho : ℝ}
    (hrho : 0 < rho)
    (hz : ∀ V : chosen, z ∉ diameterThickening 7 (V : Set E))
    (hC : C ⊆ Metric.closedBall z rho)
    (houtside : mu (Metric.ball z (2 * rho) \ F) <
      ENNReal.ofReal alpha * ENNReal.ofReal (sigma * rho / 14))
    (hCdiam : ENNReal.ofReal (sigma * rho / 2) ≤ Metric.ediam C) :
    ∑' V : touchingBadConvexSets 3 chosen C,
        Metric.ediam (diameterThickening 3 (V : Set E)) <
          Metric.ediam C := by sorry
