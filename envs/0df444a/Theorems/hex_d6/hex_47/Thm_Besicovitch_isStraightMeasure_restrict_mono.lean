-- Prove2me | Theorems.hex_d6.hex_47.Thm_Besicovitch_isStraightMeasure_restrict_mono
-- name    : Besicovitch.isStraightMeasure_restrict_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:04.661846+00:00
-- url     : https://prove2.me/theorems/d647763b-b2af-5122-a35a-57195ead110e
-- title:
--   Besicovitch: is Straight Measure restrict mono
-- statement:
--   Straightness of a Hausdorff restriction passes to measurable subsets.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Straight.lean#L50-L53
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Straight.lean#L50-L53

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.CDF
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.isStraightMeasure_restrict_mono {s t : Set X}
    (hs : IsStraightMeasure (μH[1].restrict s)) (ht : t ⊆ s) :
    IsStraightMeasure (μH[1].restrict t) := by sorry
