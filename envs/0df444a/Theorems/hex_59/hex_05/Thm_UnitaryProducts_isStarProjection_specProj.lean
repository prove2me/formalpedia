-- Prove2me | Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj
-- name    : UnitaryProducts.isStarProjection_specProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:39.580073+00:00
-- url     : https://prove2.me/theorems/590590b1-0362-5e07-bc52-e12eb9f2b546
-- title:
--   Unitary Products: is Star Projection spec Proj
-- statement:
--   Spectral projectors are orthogonal projections.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L342-L347
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L342-L347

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

theorem UnitaryProducts.isStarProjection_specProj {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) :
    IsStarProjection (specProj hA S) := by sorry
