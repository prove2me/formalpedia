-- Prove2me | Theorems.hex_6a.hex_7d.Thm_MeasureTheory_Measure_map_stdSimplexMeasure_restrict_stdSimplex_aggregate_of_unique
-- name    : MeasureTheory.Measure.map_stdSimplexMeasure_restrict_stdSimplex_aggregate_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:31:32.727938+00:00
-- url     : https://prove2.me/theorems/6a7db4a6-03b5-4dba-881a-efc892cebb64
-- title:
--   Measure: map std Simplex Measure restrict std Simplex aggregate of unique
-- statement:
--   The aggregation formula when the target has one coordinate. This is the base case for
--   fiberwise induction on a general surjective aggregation map.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Aggregation.lean#L65-L114
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Aggregation.lean#L65-L114

module
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
public import Definitions.hex_47.hex_b5.Def_StdSimplexMeasure_Measure_Aggregation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem MeasureTheory.Measure.map_stdSimplexMeasure_restrict_stdSimplex_aggregate_of_unique
    {κ : Type*} [Fintype κ] [Unique κ] [Nonempty ι]
    (f : ι → κ) :
    Measure.map (stdSimplexAggregate f)
      ((stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι)) =
    ((stdSimplexMeasure (ι := κ)).restrict (Convexity.StdSimplex.coordinateSet ℝ κ)).withDensity
      (stdSimplexAggregateDensity f) := by sorry
