-- Prove2me | Theorems.hex_99.hex_a6.Thm_UnitaryProducts_commute_evol
-- name    : UnitaryProducts.commute_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:45.843523+00:00
-- url     : https://prove2.me/theorems/99a69a53-e2ea-5363-b93f-2e8f0b5b0e72
-- title:
--   Unitary Products: commute evol
-- statement:
--   $-iG$ commutes with $e^{-iuG}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L409-L410
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L409-L410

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

theorem UnitaryProducts.commute_evol (G : 𝕄) (u : ℝ) : Commute (-I • G) (evol G u) := by sorry
