-- Prove2me | Theorems.hex_4f.hex_fb.Thm_MeasureTheory_integral_stdSimplex_fin
-- name    : MeasureTheory.integral_stdSimplex_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:29.917342+00:00
-- url     : https://prove2.me/theorems/4ffb96f3-227f-5b69-8c18-f35e6402b188
-- title:
--   Measure Theory: integral std Simplex fin
-- statement:
--   The standard-simplex integral in the chart omitting its last coordinate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L57-L100
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L57-L100

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory

theorem MeasureTheory.integral_stdSimplex_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin (n + 1) → ℝ) → E) :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)), g u ∂stdSimplexMeasure =
      ∫ v in posSimplexFin n 1, g (finSimplexPoint v) := by sorry
