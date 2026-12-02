-- Prove2me | Theorems.hex_97.hex_f3.Thm_UnitaryProducts_level_neg
-- name    : UnitaryProducts.level_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:19.224156+00:00
-- url     : https://prove2.me/theorems/97f3d658-0d32-535b-8923-1d14e457d1c6
-- title:
--   Unitary Products: level neg
-- statement:
--   Rounding toward zero is odd.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L475-L479
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L475-L479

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

theorem UnitaryProducts.level_neg (k : ℕ) (x : ℝ) : level k (-x) = -level k x := by sorry
