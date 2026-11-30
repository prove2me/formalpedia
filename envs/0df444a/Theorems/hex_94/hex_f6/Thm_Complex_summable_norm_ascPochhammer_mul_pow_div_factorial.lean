-- Prove2me | Theorems.hex_94.hex_f6.Thm_Complex_summable_norm_ascPochhammer_mul_pow_div_factorial
-- name    : Complex.summable_norm_ascPochhammer_mul_pow_div_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:48.014156+00:00
-- url     : https://prove2.me/theorems/94f61799-3d15-5284-a38e-3b904800d56c
-- title:
--   Complex: summable norm asc Pochhammer mul pow div factorial
-- statement:
--   The binomial series of `hasSum_ascPochhammer_mul_pow_div_factorial` is absolutely
--   summable inside the unit disk.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BinomialSeries.lean#L57-L73
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BinomialSeries.lean#L57-L73

module
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
set_option autoImplicit true
@[expose] public section
open scoped Topology
public section
noncomputable section
open Complex

theorem Complex.summable_norm_ascPochhammer_mul_pow_div_factorial (a t : ℂ) (ht : ‖t‖ < 1) :
    Summable fun n : ℕ =>
      ‖(ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * t ^ n‖ := by sorry
