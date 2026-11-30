-- Prove2me | Theorems.hex_8e.hex_eb.Thm_norm_exp_mul_I_sub_exp_mul_I
-- name    : norm_exp_mul_I_sub_exp_mul_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:28.845428+00:00
-- url     : https://prove2.me/theorems/8eeb9bd8-f74b-599c-acd1-73c19f51bac4
-- title:
--   norm exp mul I sub exp mul I: norm exp mul I sub exp mul I
-- statement:
--   `‖e^{ia} - e^{ib}‖ = ‖e^{i(b - a)} - 1‖`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6681-L6688
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6681-L6688

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory

theorem norm_exp_mul_I_sub_exp_mul_I (a b : ℝ) :
    ‖exp (a * I) - exp (b * I)‖ = ‖exp ((b - a : ℝ) * I) - 1‖ := by sorry
