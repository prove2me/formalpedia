-- Prove2me | Theorems.hex_aa.hex_a9.Thm_UnitaryProducts_norm_sub_le_mul_sub_off_countable
-- name    : UnitaryProducts.norm_sub_le_mul_sub_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:48.468265+00:00
-- url     : https://prove2.me/theorems/aaa973c0-c6d3-5d83-aae2-444d32f33b21
-- title:
--   Unitary Products: norm sub le mul sub off countable
-- statement:
--   Mean-value inequality off a countable set: a continuous real $f$ on $[a,b]$ with $|f'| \le C$
--   outside a countable set satisfies $|f(b) - f(a)| \le C(b - a)$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L121-L154
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L121-L154

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_sub_le_mul_sub_off_countable {f f' : ℝ → ℝ} {a b C : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ S → ‖f' t‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by sorry
