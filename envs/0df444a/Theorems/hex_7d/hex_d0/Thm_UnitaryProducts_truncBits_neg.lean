-- Prove2me | Theorems.hex_7d.hex_d0.Thm_UnitaryProducts_truncBits_neg
-- name    : UnitaryProducts.truncBits_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:23.543259+00:00
-- url     : https://prove2.me/theorems/7dd004db-0be2-5c33-933e-08fa8ffb9efb
-- title:
--   Unitary Products: trunc Bits neg
-- statement:
--   Bit truncation is odd (Example 3.2(i)).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L494-L495
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L494-L495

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

theorem UnitaryProducts.truncBits_neg (k : ℕ) (x : ℝ) : truncBits k (-x) = -truncBits k x := by sorry
