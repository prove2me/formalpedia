-- Prove2me | Theorems.hex_53.hex_71.Thm_UnitaryProducts_toEuclideanCLM_injective
-- name    : UnitaryProducts.toEuclideanCLM_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:28.833792+00:00
-- url     : https://prove2.me/theorems/5371dd6c-bb55-5464-b962-70122b198db7
-- title:
--   Unitary Products: to Euclidean CLM injective
-- statement:
--   Matrices that act equally on every vector are equal.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L530-L532
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L530-L532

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

theorem UnitaryProducts.toEuclideanCLM_injective {M N : 𝕄} (h : ∀ v, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M
    v = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) N v) : M = N := by sorry
