-- Prove2me | Theorems.hex_4d.hex_a5.Thm_UnitaryProducts_inverseLevelTime_band
-- name    : UnitaryProducts.inverseLevelTime_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:17.897838+00:00
-- url     : https://prove2.me/theorems/4da5dbee-39a0-597d-a1c9-38bb8ac40a13
-- title:
--   Unitary Products: inverse Level Time band
-- statement:
--   **The level band of a piece.**  For `t_j < x ≤ y < t_{j+1}` at the inverse levels of a
--   nondecreasing `φ`, the increase of `φ` stays between two consecutive levels:
--   `jℓ/n ≤ φ(x) - φ(0) ≤ φ(y) - φ(0) ≤ (j+1)ℓ/n`, `ℓ = φ(T) - φ(0)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L118-L143
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L118-L143

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.inverseLevelTime_band {φ : ℝ → ℝ} {T : ℝ} {n j : ℕ}
    (hT : 0 ≤ T) (hφ : MonotoneOn φ (Icc 0 T)) (hj : j < n)
    {x y : ℝ} (hx : inverseLevelTime φ T n j < x) (hxy : x ≤ y)
    (hy : y < inverseLevelTime φ T n (j + 1)) :
    (j : ℝ) * (φ T - φ 0) / n ≤ φ x - φ 0 ∧ φ x - φ 0 ≤ φ y - φ 0 ∧
      φ y - φ 0 ≤ ((j : ℝ) + 1) * (φ T - φ 0) / n := by sorry
