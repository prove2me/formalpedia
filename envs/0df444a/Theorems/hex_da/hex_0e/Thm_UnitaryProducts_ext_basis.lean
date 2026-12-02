-- Prove2me | Theorems.hex_da.hex_0e.Thm_UnitaryProducts_ext_basis
-- name    : UnitaryProducts.ext_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:12.459702+00:00
-- url     : https://prove2.me/theorems/da0e2357-900d-52e0-9735-7a9d835ee6a2
-- title:
--   Unitary Products: ext basis
-- statement:
--   Two vectors with the same coordinates in an orthonormal basis are equal.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L87-L88
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L87-L88

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
open Classical

theorem UnitaryProducts.ext_basis {x y : (EuclideanSpace ℂ (Fin d))} (h : ∀ j, ⟪b j, x⟫_ℂ = ⟪b j, y⟫_ℂ) : x = y := by sorry
