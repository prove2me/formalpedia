-- Prove2me | Theorems.hex_77.hex_73.Thm_DirichletTransform_TwoVariable_hasSum_quadraticSeries_row
-- name    : DirichletTransform.TwoVariable.hasSum_quadraticSeries_row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:01.635072+00:00
-- url     : https://prove2.me/theorems/77739943-28c3-52bb-a991-520245454789
-- title:
--   Two Variable: has Sum quadratic Series row
-- statement:
--   Summing a row is the ordinary binomial series used on p. 165.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L209-L228
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L209-L228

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

theorem DirichletTransform.TwoVariable.hasSum_quadraticSeries_row (a c w : ℂ) (m : ℕ) (hw : ‖w‖ < 1) :
    HasSum (fun k => quadraticSeriesCoeff a c m k * w ^ (2 * (m + k)))
      (((ascPochhammer ℂ (2 * m)).eval a /
        ((ascPochhammer ℂ m).eval c * m.factorial)) * w ^ (2 * m) /
          (1 + w ^ 2) ^ (a + (2 * m : ℕ))) := by sorry
