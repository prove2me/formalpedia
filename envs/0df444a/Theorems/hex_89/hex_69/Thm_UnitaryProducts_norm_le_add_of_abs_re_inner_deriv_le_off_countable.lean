-- Prove2me | Theorems.hex_89.hex_69.Thm_UnitaryProducts_norm_le_add_of_abs_re_inner_deriv_le_off_countable
-- name    : UnitaryProducts.norm_le_add_of_abs_re_inner_deriv_le_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:02:55.900515+00:00
-- url     : https://prove2.me/theorems/8969b3bf-d898-563b-8905-56825a7983fa
-- title:
--   Unitary Products: norm le add of abs re inner deriv le off countable
-- statement:
--   **A mean-value bound in the radial direction.**  A curve in an inner-product space whose
--   velocity has radial component at most `C` in absolute value moves at most `C (b - a)` away from
--   the origin: the estimate is obtained from `‖y‖ = lim √(‖y‖² + ε)`, whose derivative is
--   `Re ⟪y, y'⟫/√(‖y‖² + ε)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L160-L218
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L160-L218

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

theorem UnitaryProducts.norm_le_add_of_abs_re_inner_deriv_le_off_countable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {y y' : ℝ → E} {a b C : ℝ} (S : Set ℝ) (hS : S.Countable) (hab : a ≤
      b) (hC : 0 ≤ C)
    (hyc : ContinuousOn y (Icc a b))
    (hy : ∀ t ∈ Ioo a b, t ∉ S → HasDerivWithinAt y (y' t) (Icc a b) t)
    (hre : ∀ t ∈ Ioo a b, t ∉ S → |(inner ℂ (y t) (y' t) : ℂ).re| ≤ C * ‖y t‖) :
    ‖y b‖ ≤ ‖y a‖ + C * (b - a) := by sorry
