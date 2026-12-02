-- Prove2me | Theorems.hex_b0.hex_fe.Thm_UnitaryProducts_abs_sub_level_lt
-- name    : UnitaryProducts.abs_sub_level_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:15.658534+00:00
-- url     : https://prove2.me/theorems/b0fe9a17-b632-522f-ba4b-a06bd95cce33
-- title:
--   Unitary Products: abs sub level lt
-- statement:
--   $|2^kx - 2^k[x]_k| < 1$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L467-L472
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L467-L472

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

theorem UnitaryProducts.abs_sub_level_lt (k : ℕ) (x : ℝ) : |(2 : ℝ) ^ k * x - level k x| < 1 := by sorry
