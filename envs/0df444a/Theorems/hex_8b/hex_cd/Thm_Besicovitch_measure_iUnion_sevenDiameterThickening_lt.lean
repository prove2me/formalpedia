-- Prove2me | Theorems.hex_8b.hex_cd.Thm_Besicovitch_measure_iUnion_sevenDiameterThickening_lt
-- name    : Besicovitch.measure_iUnion_sevenDiameterThickening_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:10.596987+00:00
-- url     : https://prove2.me/theorems/8bcd93e6-dafa-58d7-abff-217993e31fed
-- title:
--   Besicovitch: measure i Union seven Diameter Thickening lt
-- statement:
--   The seven-diameter enlargements have less mass than the retained core.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexThickening.lean#L57-L77
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexThickening.lean#L57-L77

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

theorem Besicovitch.measure_iUnion_sevenDiameterThickening_lt {mu : Measure E}
    (hmu : IsStraightMeasure mu) {F : Set E} (hF : MeasurableSet F)
    {alpha : ℝ} (halpha : 0 < alpha) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / 15) * mu F) :
    mu (⋃ V : chosen, diameterThickening 7 (V : Set E)) < mu F := by sorry
