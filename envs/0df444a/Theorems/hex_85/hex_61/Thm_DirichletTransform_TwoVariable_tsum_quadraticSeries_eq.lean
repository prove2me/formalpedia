-- Prove2me | Theorems.hex_85.hex_61.Thm_DirichletTransform_TwoVariable_tsum_quadraticSeries_eq
-- name    : DirichletTransform.TwoVariable.tsum_quadraticSeries_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:00.982586+00:00
-- url     : https://prove2.me/theorems/85619c45-0e08-41d7-adf7-b1fbf501530a
-- title:
--   Two Variable: tsum quadratic Series eq
-- statement:
--   Regroup the absolutely convergent double series by its total degree.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L178-L206
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L178-L206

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

theorem DirichletTransform.TwoVariable.tsum_quadraticSeries_eq (a c w : ℂ) (hc : 1 / 2 ≤ c.re)
    (hw : 4 * (‖a‖ + 1) * ‖w‖ < 1 / 2) :
    (∑' m, ∑' k, quadraticSeriesCoeff a c m k * w ^ (2 * (m + k))) =
      ∑' n, ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a + 1 - c) /
        ((ascPochhammer ℂ n).eval c * n.factorial)) * w ^ (2 * n) := by sorry
