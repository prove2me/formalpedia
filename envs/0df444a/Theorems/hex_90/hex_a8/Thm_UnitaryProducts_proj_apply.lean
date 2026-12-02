-- Prove2me | Theorems.hex_90.hex_a8.Thm_UnitaryProducts_proj_apply
-- name    : UnitaryProducts.proj_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:19.666658+00:00
-- url     : https://prove2.me/theorems/90a83ace-061b-5162-b909-502b62bee24c
-- title:
--   Unitary Products: proj apply
-- statement:
--   `proj b ev S x` is the sum of the coordinates of `x` along the selected basis vectors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L101-L103
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L101-L103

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

theorem UnitaryProducts.proj_apply (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    proj b ev S x = ∑ i ∈ idx ev S, ⟪b i, x⟫_ℂ • b i := by sorry
