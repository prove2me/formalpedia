-- Prove2me | Theorems.hex_a5.hex_4d.Thm_MeasureTheory_Measure_stdSimplexMeasure_unique
-- name    : MeasureTheory.Measure.stdSimplexMeasure_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:44:16.944155+00:00
-- url     : https://prove2.me/theorems/a54d6787-6591-462c-a897-3e6217a00800
-- title:
--   Measure: std Simplex Measure unique
-- statement:
--   Restating `stdSimplexMeasureAt_of_unique` in terms of `stdSimplexMeasure`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L246-L248
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L246-L248

module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem MeasureTheory.Measure.stdSimplexMeasure_unique [Unique ι] :
    stdSimplexMeasure (ι := ι) = dirac (fun _ ↦ (1 : ℝ)) := by sorry
