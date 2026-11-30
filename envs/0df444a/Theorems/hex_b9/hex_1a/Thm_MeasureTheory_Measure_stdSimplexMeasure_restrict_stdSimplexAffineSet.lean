-- Prove2me | Theorems.hex_b9.hex_1a.Thm_MeasureTheory_Measure_stdSimplexMeasure_restrict_stdSimplexAffineSet
-- name    : MeasureTheory.Measure.stdSimplexMeasure_restrict_stdSimplexAffineSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:04:58.962813+00:00
-- url     : https://prove2.me/theorems/b91a0365-c152-4a83-b14f-af25bfa972f8
-- title:
--   Measure: std Simplex Measure restrict std Simplex Affine Set
-- statement:
--   The coordinate Lebesgue measure is supported on `stdSimplexAffineSet`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L251-L271
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L251-L271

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

theorem MeasureTheory.Measure.stdSimplexMeasure_restrict_stdSimplexAffineSet :
  stdSimplexMeasure (ι := ι) =
    stdSimplexMeasure.restrict stdSimplexAffineSet := by sorry
