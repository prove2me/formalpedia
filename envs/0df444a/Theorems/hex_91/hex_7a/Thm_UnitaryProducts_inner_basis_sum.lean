-- Prove2me | Theorems.hex_91.hex_7a.Thm_UnitaryProducts_inner_basis_sum
-- name    : UnitaryProducts.inner_basis_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:35.115733+00:00
-- url     : https://prove2.me/theorems/917a997b-97f7-59a0-bfcd-8320223f6173
-- title:
--   Unitary Products: inner basis sum
-- statement:
--   Coordinates of a finite combination of an orthonormal basis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L72-L75
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L72-L75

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

theorem UnitaryProducts.inner_basis_sum (s : Finset (Fin d)) (l : Fin d → ℂ) (j : Fin d) :
    ⟪b j, ∑ i ∈ s, l i • b i⟫_ℂ = if j ∈ s then l j else 0 := by sorry
