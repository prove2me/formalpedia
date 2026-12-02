-- Prove2me | Theorems.hex_ba.hex_19.Thm_UnitaryProducts_toEuclideanCLM_one_sub_specProj
-- name    : UnitaryProducts.toEuclideanCLM_one_sub_specProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:54.122325+00:00
-- url     : https://prove2.me/theorems/ba198f7b-6189-51da-bcb5-a2e717a0a3cf
-- title:
--   Unitary Products: to Euclidean CLM one sub spec Proj
-- statement:
--   The image under `𝒯` of `1 - P_S` is the projector onto the complementary group of
--   eigenvectors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L362-L368
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L362-L368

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

theorem UnitaryProducts.toEuclideanCLM_one_sub_specProj {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) :
    𝒯 (1 - specProj hA S) = proj hA.eigenvectorBasis hA.eigenvalues Sᶜ := by sorry
