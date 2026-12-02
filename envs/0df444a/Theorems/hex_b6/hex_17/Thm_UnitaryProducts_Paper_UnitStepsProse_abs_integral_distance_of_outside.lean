-- Prove2me | Theorems.hex_b6.hex_17.Thm_UnitaryProducts_Paper_UnitStepsProse_abs_integral_distance_of_outside
-- name    : UnitaryProducts.Paper.UnitStepsProse.abs_integral_distance_of_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:41.146201+00:00
-- url     : https://prove2.me/theorems/b617af57-1d9c-51a4-95f2-d833355be29d
-- title:
--   Unit Steps Prose: abs integral distance of outside
-- statement:
--   the proof of Lemma A.1, the quadratic Taylor bound: integrating distance from a point outside
--   the interval
--   is the trapezoid area, with orientation removed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L59-L79
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L59-L79

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open Set Real MeasureTheory

theorem UnitaryProducts.Paper.UnitStepsProse.abs_integral_distance_of_outside {a b c : ℝ}
    (hc : c ≤ min a b ∨ max a b ≤ c) :
    |(∫ u in a..b, |u - c|)| = (|a - c| + |b - c|) * |b - a| / 2 := by sorry
