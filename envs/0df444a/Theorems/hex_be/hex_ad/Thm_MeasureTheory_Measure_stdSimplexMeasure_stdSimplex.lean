-- Prove2me | Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
-- name    : MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:43:59.144821+00:00
-- url     : https://prove2.me/theorems/bead6d8b-3197-5a20-ad24-58372322e102
-- title:
--   Measure: std Simplex Measure std Simplex
-- statement:
--   Extended real evaluation of the measure of the standard simplex. The value is
--   $1/(k-1)!$ where `k = Fintype.card ι`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L315-L325
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean#L315-L325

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

theorem MeasureTheory.Measure.stdSimplexMeasure_stdSimplex [Nonempty ι] :
  stdSimplexMeasure (Convexity.StdSimplex.coordinateSet ℝ ι) =
    1 / (Nat.factorial (Fintype.card ι - 1) : ENNReal) := by sorry
