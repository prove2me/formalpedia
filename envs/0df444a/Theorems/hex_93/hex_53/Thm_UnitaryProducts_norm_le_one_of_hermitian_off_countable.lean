-- Prove2me | Theorems.hex_93.hex_53.Thm_UnitaryProducts_norm_le_one_of_hermitian_off_countable
-- name    : UnitaryProducts.norm_le_one_of_hermitian_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:53.907287+00:00
-- url     : https://prove2.me/theorems/93539801-46df-5083-bec5-19e62bd368de
-- title:
--   Unitary Products: norm le one of hermitian off countable
-- statement:
--   **A Hermitian generator keeps a contraction a contraction**, the equation being required only
--   outside a countable set `S`: for every vector `v` the radial component of `-i K U v` vanishes.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L255-L278
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L255-L278

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_le_one_of_hermitian_off_countable {K U : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hK : ∀ t ∈ Icc a b, t ∉ S → (K t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (K t * U t)) (Icc a b) t)
    (hUa : ‖U a‖ ≤ 1) : ∀ t ∈ Icc a b, ‖U t‖ ≤ 1 := by sorry
