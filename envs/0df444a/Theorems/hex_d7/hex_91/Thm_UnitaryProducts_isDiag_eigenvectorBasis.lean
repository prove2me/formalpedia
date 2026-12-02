-- Prove2me | Theorems.hex_d7.hex_91.Thm_UnitaryProducts_isDiag_eigenvectorBasis
-- name    : UnitaryProducts.isDiag_eigenvectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:24.261002+00:00
-- url     : https://prove2.me/theorems/d7916627-2860-56b2-9ad5-8278387ec916
-- title:
--   Unitary Products: is Diag eigenvector Basis
-- statement:
--   A Hermitian matrix is diagonal in its eigenvector basis, with its eigenvalues.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L301-L313
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L301-L313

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

theorem UnitaryProducts.isDiag_eigenvectorBasis {A : 𝕄} (hA : A.IsHermitian) :
    IsDiag hA.eigenvectorBasis hA.eigenvalues (𝒯 A) := by sorry
