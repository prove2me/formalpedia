-- Prove2me | Theorems.hex_d2.hex_9d.Thm_UnitaryProducts_norm_sub_le_integral_off_countable
-- name    : UnitaryProducts.norm_sub_le_integral_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:34.057559+00:00
-- url     : https://prove2.me/theorems/d29d94e2-3bbd-5a14-a5c9-5615392747fc
-- title:
--   Unitary Products: norm sub le integral off countable
-- statement:
--   A continuous $f$ on $[a,b]$ with $\|f'\| \le B$ outside a countable set, $B$ integrable,
--   satisfies $\|f(b) - f(a)\| \le \int_a^b B$: the fundamental theorem of calculus off a countable set
--   (Dieudonné (8.7.1) in the paper), as used for Theorem 2.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DuhamelIntegral.lean#L29-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DuhamelIntegral.lean#L29-L45

module
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace

theorem UnitaryProducts.norm_sub_le_integral_off_countable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {B : ℝ → ℝ} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → ‖deriv f t‖ ≤ B t)
    (hi : IntervalIntegrable B volume a b) :
    ‖f b - f a‖ ≤ ∫ t in a..b, B t := by sorry
