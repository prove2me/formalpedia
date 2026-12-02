-- Prove2me | Theorems.hex_a6.hex_1a.Thm_Besicovitch_diam_lt_measure_univ_div_of_mem_badConvexSets
-- name    : Besicovitch.diam_lt_measure_univ_div_of_mem_badConvexSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:50.623514+00:00
-- url     : https://prove2.me/theorems/a61aa133-ab2f-59d4-a042-3cdb7605ad0b
-- title:
--   Besicovitch: diam lt measure univ div of mem bad Convex Sets
-- statement:
--   The total mass supplies a uniform real diameter bound for all bad convex sets.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L68-L83
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L68-L83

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

theorem Besicovitch.diam_lt_measure_univ_div_of_mem_badConvexSets {mu : Measure E}
    [IsFiniteMeasure mu] {F V : Set E} {alpha : ℝ} (halpha : 0 < alpha)
    (hV : V ∈ badConvexSets mu F alpha) :
    Metric.diam V < (mu Set.univ).toReal / alpha := by sorry
