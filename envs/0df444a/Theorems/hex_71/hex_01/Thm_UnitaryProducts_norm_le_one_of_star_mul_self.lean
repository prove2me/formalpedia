-- Prove2me | Theorems.hex_71.hex_01.Thm_UnitaryProducts_norm_le_one_of_star_mul_self
-- name    : UnitaryProducts.norm_le_one_of_star_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:13.759258+00:00
-- url     : https://prove2.me/theorems/7101cdd8-5538-5892-a54f-56f9f53de8bc
-- title:
--   Unitary Products: norm le one of star mul self
-- statement:
--   An isometry has operator norm at most one (the C⋆-identity).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L377-L379
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L377-L379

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

theorem UnitaryProducts.norm_le_one_of_star_mul_self {X : 𝕄} (h : star X * X = 1) : ‖X‖ ≤ 1 := by sorry
