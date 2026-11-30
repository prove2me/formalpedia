-- Prove2me | Theorems.hex_57.hex_c2.Thm_lintegral_posSimplex_comp_sum
-- name    : lintegral_posSimplex_comp_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:08.330617+00:00
-- url     : https://prove2.me/theorems/57c2a105-fe95-45a4-86d4-22f48032c3aa
-- title:
--   lintegral pos Simplex comp sum: lintegral pos Simplex comp sum
-- statement:
--   Pushing an arbitrary finite-dimensional positive simplex forward under the coordinate-sum
--   map. Requires a nonempty index type so that the exponent `card α - 1` is well-defined.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/SumIntegral.lean#L216-L261
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/SumIntegral.lean#L216-L261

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

theorem lintegral_posSimplex_comp_sum {α : Type*} [Fintype α] [Nonempty α]
    (r : ℝ) (hr : 0 ≤ r) (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (∑ i, x i) =
      ∫⁻ s in Set.Icc (0 : ℝ) r,
        g s * (ENNReal.ofReal s ^ (Fintype.card α - 1) /
          Nat.factorial (Fintype.card α - 1)) := by sorry
