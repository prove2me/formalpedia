-- Prove2me | Theorems.hex_6a.hex_34.Thm_lintegral_Icc_triangle_swap
-- name    : lintegral_Icc_triangle_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:31.438071+00:00
-- url     : https://prove2.me/theorems/6a343d22-d1f5-4f45-9992-5e8d677ce557
-- title:
--   lintegral Icc triangle swap: lintegral Icc triangle swap
-- statement:
--   Tonelli's theorem on the triangle `0 ≤ t ≤ s ≤ r`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/SumIntegral.lean#L26-L84
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/SumIntegral.lean#L26-L84

module
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem lintegral_Icc_triangle_swap (r : ℝ) (_hr : 0 ≤ r)
    (F : ℝ → ℝ → ENNReal) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ t in Set.Icc (0 : ℝ) r, ∫⁻ s in Set.Icc t r, F t s =
      ∫⁻ s in Set.Icc (0 : ℝ) r, ∫⁻ t in Set.Icc (0 : ℝ) s, F t s := by sorry
