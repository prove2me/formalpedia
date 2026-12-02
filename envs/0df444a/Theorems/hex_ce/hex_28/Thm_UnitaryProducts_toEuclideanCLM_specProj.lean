-- Prove2me | Theorems.hex_ce.hex_28.Thm_UnitaryProducts_toEuclideanCLM_specProj
-- name    : UnitaryProducts.toEuclideanCLM_specProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:13.093301+00:00
-- url     : https://prove2.me/theorems/ce28297c-1119-50f4-83ba-8d5914921b42
-- title:
--   Unitary Products: to Euclidean CLM spec Proj
-- statement:
--   The operator of `specProj hA S` is `proj` in the eigenvector basis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L324-L326
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L324-L326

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
open Classical

theorem UnitaryProducts.toEuclideanCLM_specProj {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) :
    𝒯 (specProj hA S) = proj hA.eigenvectorBasis hA.eigenvalues S := by sorry
