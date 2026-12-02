-- Prove2me | Theorems.hex_5f.hex_17.Thm_UnitaryProducts_re_inner_I_smul_hermitian_eq_zero
-- name    : UnitaryProducts.re_inner_I_smul_hermitian_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:13.516364+00:00
-- url     : https://prove2.me/theorems/5f17cbad-bb86-5bea-85bd-c9a18166bb84
-- title:
--   Unitary Products: re inner I smul hermitian eq zero
-- statement:
--   The radial component of `-i H y` vanishes for Hermitian `H`: this is why a Hermitian
--   generator does not change the length of the state.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L243-L251
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L243-L251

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

theorem UnitaryProducts.re_inner_I_smul_hermitian_eq_zero {X : 𝕄} (hX : X.IsHermitian)
    (y : EuclideanSpace ℂ (Fin d)) :
    (inner ℂ y ((-I : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ) X y)) : ℂ).re = 0 := by sorry
