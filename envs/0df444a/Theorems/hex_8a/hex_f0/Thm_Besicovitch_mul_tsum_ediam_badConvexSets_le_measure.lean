-- Prove2me | Theorems.hex_8a.hex_f0.Thm_Besicovitch_mul_tsum_ediam_badConvexSets_le_measure
-- name    : Besicovitch.mul_tsum_ediam_badConvexSets_le_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:05.360794+00:00
-- url     : https://prove2.me/theorems/8af0d4d6-3326-52f1-ab90-ab86eb2c062c
-- title:
--   Besicovitch: mul tsum ediam bad Convex Sets le measure
-- statement:
--   Disjoint bad convex sets contained in an ambient set charge only its mass outside the core.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexPacking.lean#L30-L60
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexPacking.lean#L30-L60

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

theorem Besicovitch.mul_tsum_ediam_badConvexSets_le_measure
    {mu : Measure E}
    {F ambient : Set E}
    (hF : MeasurableSet F) {alpha : ℝ} {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    (hcontained : ∀ V ∈ chosen, V ⊆ ambient) :
    ENNReal.ofReal alpha *
      ∑' V : chosen, Metric.ediam (V : Set E) ≤
        mu (ambient \ F) := by sorry
