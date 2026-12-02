-- Prove2me | Theorems.hex_72.hex_4f.Thm_UnitaryProducts_switchTime_mono
-- name    : UnitaryProducts.switchTime_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:59.787796+00:00
-- url     : https://prove2.me/theorems/724ff5ff-b498-59e1-9d17-9c16db86f3a2
-- title:
--   Unitary Products: switch Time mono
-- statement:
--   Nonnegative durations give nondecreasing switch times.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L444-L445
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L444-L445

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

theorem UnitaryProducts.switchTime_mono {τ : ℕ → ℝ} (hτ : ∀ j, 0 ≤ τ j) : Monotone (switchTime τ) := by sorry
