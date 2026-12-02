-- Prove2me | Theorems.hex_50.hex_20.Thm_UnitaryProducts_level_nonempty
-- name    : UnitaryProducts.level_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:47.1173+00:00
-- url     : https://prove2.me/theorems/50202521-3255-50da-98ef-725673a0e8aa
-- title:
--   Unitary Products: level nonempty
-- statement:
--   The set defining $t_j$ contains $T$ when $\varphi(T) \ge \varphi(0)$ and $j \le n$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L61-L68
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L61-L68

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

theorem UnitaryProducts.level_nonempty {φ : ℝ → ℝ} {T : ℝ} {n j : ℕ}
    (hT : 0 ≤ T) (hℓ : 0 ≤ φ T - φ 0) (hj : j ≤ n) :
    {x ∈ Icc 0 T | (j : ℝ) * (φ T - φ 0) / n ≤ φ x - φ 0}.Nonempty := by sorry
