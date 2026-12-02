-- Prove2me | Theorems.hex_78.hex_2a.Thm_UnitaryProducts_abs_sub_truncBits_lt
-- name    : UnitaryProducts.abs_sub_truncBits_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:22.797883+00:00
-- url     : https://prove2.me/theorems/782a4fb2-9b69-549d-8ae4-352e092b0f67
-- title:
--   Unitary Products: abs sub trunc Bits lt
-- statement:
--   $|x - [x]_k| < 2^{-k}$ (Example 3.2, proof of (ii)).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L482-L487
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L482-L487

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

theorem UnitaryProducts.abs_sub_truncBits_lt (k : ℕ) (x : ℝ) : |x - truncBits k x| < ((2 : ℝ) ^ k)⁻¹ := by sorry
