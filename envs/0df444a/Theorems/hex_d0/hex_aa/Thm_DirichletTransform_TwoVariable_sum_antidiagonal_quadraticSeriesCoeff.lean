-- Prove2me | Theorems.hex_d0.hex_aa.Thm_DirichletTransform_TwoVariable_sum_antidiagonal_quadraticSeriesCoeff
-- name    : DirichletTransform.TwoVariable.sum_antidiagonal_quadraticSeriesCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:53.842787+00:00
-- url     : https://prove2.me/theorems/d0aa3615-ce05-575b-bded-18f64d2d6949
-- title:
--   Two Variable: sum antidiagonal quadratic Series Coeff
-- statement:
--   The finite convolution that collapses Carlson's double series.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L38-L72
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L38-L72

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.sum_antidiagonal_quadraticSeriesCoeff (a c : ℂ) (hc : 0 < c.re) (n : ℕ) :
    ∑ mk ∈ Finset.antidiagonal n, quadraticSeriesCoeff a c mk.1 mk.2 =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a + 1 - c) /
        ((ascPochhammer ℂ n).eval c * n.factorial) := by sorry
