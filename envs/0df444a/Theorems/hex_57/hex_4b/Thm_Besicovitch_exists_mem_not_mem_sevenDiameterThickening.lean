-- Prove2me | Theorems.hex_57.hex_4b.Thm_Besicovitch_exists_mem_not_mem_sevenDiameterThickening
-- name    : Besicovitch.exists_mem_not_mem_sevenDiameterThickening
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:09.300734+00:00
-- url     : https://prove2.me/theorems/574b996a-18c0-5fd9-8ffb-fc03ab3931af
-- title:
--   Besicovitch: exists mem not mem seven Diameter Thickening
-- statement:
--   Consequently, some point of the retained core lies outside every seven-diameter
--   enlargement.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexThickening.lean#L81-L96
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexThickening.lean#L81-L96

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

theorem Besicovitch.exists_mem_not_mem_sevenDiameterThickening {mu : Measure E}
    (hmu : IsStraightMeasure mu) {F : Set E} (hF : MeasurableSet F)
    {alpha : ℝ} (halpha : 0 < alpha) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha) (hcountable : chosen.Countable)
    (hdisjoint : chosen.PairwiseDisjoint id)
    (houtside : mu Fᶜ < ENNReal.ofReal (alpha / 15) * mu F) :
    ∃ z ∈ F,
      ∀ V : chosen, z ∉ diameterThickening 7 (V : Set E) := by sorry
