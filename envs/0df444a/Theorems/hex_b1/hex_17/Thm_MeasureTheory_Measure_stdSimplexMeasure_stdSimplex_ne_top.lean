-- Prove2me | Theorems.hex_b1.hex_17.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex_ne_top
-- name    : MeasureTheory.Measure.stdSimplexMeasure_stdSimplex_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:43:55.140839+00:00
-- url     : https://prove2.me/theorems/b11724eb-89dc-5012-accc-d68c99ddc10b
-- title:
--   Measure: std Simplex Measure std Simplex ne top
-- statement:
--   The measure of the standard simplex is finite.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L335-L338
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L335-L338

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

theorem MeasureTheory.Measure.stdSimplexMeasure_stdSimplex_ne_top [Nonempty ι] :
    stdSimplexMeasure (Convexity.StdSimplex.coordinateSet ℝ ι) ≠ ⊤ := by sorry
