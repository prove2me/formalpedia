-- Prove2me | Theorems.hex_9e.hex_ee.Thm_Besicovitch_exists_straight_measure_restrict_subset
-- name    : Besicovitch.exists_straight_measure_restrict_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:29.129722+00:00
-- url     : https://prove2.me/theorems/9eee5390-0944-5c3d-b5b9-39055bf0ce62
-- title:
--   Besicovitch: exists straight measure restrict subset
-- statement:
--   Every measurable set of positive finite Hausdorff one-measure has a positive straight piece.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Straight.lean#L606-L871
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Straight.lean#L606-L871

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

theorem Besicovitch.exists_straight_measure_restrict_subset [SecondCountableTopology X] [CompleteSpace X]
    {e : Set X} (he : MeasurableSet e)
    (he_pos : 0 < μH[1] e) (he_fin : μH[1] e < ∞) :
    ∃ a : Set X, MeasurableSet a ∧ a ⊆ e ∧ 0 < μH[1] a ∧
      IsStraightMeasure (μH[1].restrict a) := by sorry
