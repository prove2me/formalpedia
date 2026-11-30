-- Prove2me | Theorems.hex_7b.hex_57.Thm_MeasureTheory_integral_posSimplexFin_scale
-- name    : MeasureTheory.integral_posSimplexFin_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:43.077156+00:00
-- url     : https://prove2.me/theorems/7b57deaa-5b9e-5a9b-9983-19759e1a7332
-- title:
--   Measure Theory: integral pos Simplex Fin scale
-- statement:
--   Dilation of the solid simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L206-L225
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L206-L225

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

theorem MeasureTheory.integral_posSimplexFin_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℝ) → E) {r : ℝ} (hr : 0 < r) :
    ∫ v in posSimplexFin n r, g v =
      r ^ n • ∫ v in posSimplexFin n 1, g (r • v) := by sorry
