-- Prove2me | Theorems.hex_52.hex_8c.Thm_UnitaryProducts_truncBits_eq_self_iff
-- name    : UnitaryProducts.truncBits_eq_self_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:17.698228+00:00
-- url     : https://prove2.me/theorems/528c7ab4-d6f9-55b3-ab8f-74ca095add7f
-- title:
--   Unitary Products: trunc Bits eq self iff
-- statement:
--   $[x]_k=x$ exactly when $x\in2^{-k}\mathbb Z$, so bit truncation changes a number exactly when
--   it is not a multiple of $2^{-k}$ (the paragraph before Example 3.2).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L499-L507
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L499-L507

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

theorem UnitaryProducts.truncBits_eq_self_iff (k : ℕ) (x : ℝ) : truncBits k x = x ↔ ∃ m : ℤ, x = m / 2 ^ k := by sorry
