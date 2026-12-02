-- Prove2me | Theorems.hex_a6.hex_7d.Thm_Besicovitch_exists_countable_disjoint_badConvexSets
-- name    : Besicovitch.exists_countable_disjoint_badConvexSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:40.672898+00:00
-- url     : https://prove2.me/theorems/a67dde87-487d-50d2-8318-65bf8ed2da28
-- title:
--   Besicovitch: exists countable disjoint bad Convex Sets
-- statement:
--   The bad convex sets have a countable disjoint scale-dominating subfamily.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L106-L116
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L106-L116

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem Besicovitch.exists_countable_disjoint_badConvexSets [TopologicalSpace.SeparableSpace E] [Nontrivial E]
    {mu : Measure E} [IsFiniteMeasure mu]
    (F : Set E) {alpha : ℝ} (halpha : 0 < alpha) :
    ∃ chosen ⊆ badConvexSets mu F alpha, chosen.PairwiseDisjoint id ∧ chosen.Countable ∧
      ∀ V ∈ badConvexSets mu F alpha, ∃ W ∈ chosen,
        (V ∩ W).Nonempty ∧ Metric.diam V < 2 * Metric.diam W := by sorry
