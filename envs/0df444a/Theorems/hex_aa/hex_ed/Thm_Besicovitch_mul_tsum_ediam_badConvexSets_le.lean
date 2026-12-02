-- Prove2me | Theorems.hex_aa.hex_ed.Thm_Besicovitch_mul_tsum_ediam_badConvexSets_le
-- name    : Besicovitch.mul_tsum_ediam_badConvexSets_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:04.848072+00:00
-- url     : https://prove2.me/theorems/aaed1c67-f3d3-53ae-ae49-ece119c3b02e
-- title:
--   Besicovitch: mul tsum ediam bad Convex Sets le
-- statement:
--   Disjoint bad convex sets have total extended diameter controlled by the mass outside the
--   compact core.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexPacking.lean#L64-L91
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexPacking.lean#L64-L91

module
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

theorem Besicovitch.mul_tsum_ediam_badConvexSets_le
    {mu : Measure E}
    {F : Set E}
    (hF : MeasurableSet F) {alpha : ℝ} {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id) :
    ENNReal.ofReal alpha *
      ∑' V : chosen, Metric.ediam (V : Set E) ≤ mu Fᶜ := by sorry
