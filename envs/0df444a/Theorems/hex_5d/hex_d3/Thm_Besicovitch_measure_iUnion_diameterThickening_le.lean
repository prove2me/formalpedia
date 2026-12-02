-- Prove2me | Theorems.hex_5d.hex_d3.Thm_Besicovitch_measure_iUnion_diameterThickening_le
-- name    : Besicovitch.measure_iUnion_diameterThickening_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:10.242994+00:00
-- url     : https://prove2.me/theorems/5dd3fa97-3bca-5731-9c7d-2a70bd2ceba7
-- title:
--   Besicovitch: measure i Union diameter Thickening le
-- statement:
--   Straightness bounds the mass of all diameter thickenings by their total expanded diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexThickening.lean#L31-L54
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexThickening.lean#L31-L54

module
public import Definitions.hex_f6.hex_e9.Def_Besicovitch_Rectifiability_BadConvexPacking
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

theorem Besicovitch.measure_iUnion_diameterThickening_le {mu : Measure E}
    (hmu : IsStraightMeasure mu) {alpha p : ℝ} (halpha : 0 < alpha) (hp : 0 ≤ p)
    {F : Set E} {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable) :
    mu (⋃ V : chosen, diameterThickening p (V : Set E)) ≤
      ENNReal.ofReal (2 * p + 1) *
        ∑' V : chosen, Metric.ediam (V : Set E) := by sorry
