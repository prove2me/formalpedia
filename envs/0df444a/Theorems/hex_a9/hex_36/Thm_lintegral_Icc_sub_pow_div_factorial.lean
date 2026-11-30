-- Prove2me | Theorems.hex_a9.hex_36.Thm_lintegral_Icc_sub_pow_div_factorial
-- name    : lintegral_Icc_sub_pow_div_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:52.458842+00:00
-- url     : https://prove2.me/theorems/a936f04e-6f3b-55d2-a052-7366c23a35da
-- title:
--   lintegral Icc sub pow div factorial: lintegral Icc sub pow div factorial
-- statement:
--   The one-dimensional integral used in the positive-simplex volume induction.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L133-L187
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Basic.lean#L133-L187

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem lintegral_Icc_sub_pow_div_factorial (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Set.Icc (0 : ℝ) r,
        ENNReal.ofReal (r - t) ^ n / Nat.factorial n =
      ENNReal.ofReal r ^ (n + 1) / Nat.factorial (n + 1) := by sorry
