-- Prove2me | Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero
-- name    : UnitaryProducts.switchTime_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:05.621168+00:00
-- url     : https://prove2.me/theorems/c74fecfb-b198-56ef-ac50-f296e3255688
-- title:
--   Unitary Products: switch Time zero
-- statement:
--   $t_0 = 0$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L448-L448
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L448-L448

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.switchTime_zero (τ : ℕ → ℝ) : switchTime τ 0 = 0 := by sorry
