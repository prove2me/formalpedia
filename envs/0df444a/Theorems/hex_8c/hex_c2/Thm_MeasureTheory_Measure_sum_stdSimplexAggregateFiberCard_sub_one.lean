-- Prove2me | Theorems.hex_8c.hex_c2.Thm_MeasureTheory_Measure_sum_stdSimplexAggregateFiberCard_sub_one
-- name    : MeasureTheory.Measure.sum_stdSimplexAggregateFiberCard_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:48:50.736862+00:00
-- url     : https://prove2.me/theorems/8cc2e5b5-5bc5-4768-b63b-edca6e503e9d
-- title:
--   Measure: sum std Simplex Aggregate Fiber Card sub one
-- statement:
--   For a surjective aggregation, the total degree of the aggregation density is the difference
--   between the dimensions of the source and target affine coordinate spaces.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Aggregation.lean#L43-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Aggregation.lean#L43-L61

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

theorem MeasureTheory.Measure.sum_stdSimplexAggregateFiberCard_sub_one
    {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f) :
    ∑ k, (stdSimplexAggregateFiberCard f k - 1) =
      Fintype.card ι - Fintype.card κ := by sorry
