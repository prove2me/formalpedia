-- Prove2me | Theorems.hex_52.hex_25.Thm_UnitaryProducts_abs_sub_truncBits_le
-- name    : UnitaryProducts.abs_sub_truncBits_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:15.007423+00:00
-- url     : https://prove2.me/theorems/52254bab-9982-5d70-aa6c-89c1e65537ed
-- title:
--   Unitary Products: abs sub trunc Bits le
-- statement:
--   $|x - [x]_k| \le 2^{-k}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L490-L491
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L490-L491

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

theorem UnitaryProducts.abs_sub_truncBits_le (k : ℕ) (x : ℝ) : |x - truncBits k x| ≤ ((2 : ℝ) ^ k)⁻¹ := by sorry
