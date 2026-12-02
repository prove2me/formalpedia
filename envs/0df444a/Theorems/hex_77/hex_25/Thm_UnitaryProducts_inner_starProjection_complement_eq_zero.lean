-- Prove2me | Theorems.hex_77.hex_25.Thm_UnitaryProducts_inner_starProjection_complement_eq_zero
-- name    : UnitaryProducts.inner_starProjection_complement_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:36.800627+00:00
-- url     : https://prove2.me/theorems/7725356e-da36-5433-88c4-de13c9cc8595
-- title:
--   Unitary Products: inner star Projection complement eq zero
-- statement:
--   A star projection has orthogonal range and complementary range.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L407-L418
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L407-L418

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

theorem UnitaryProducts.inner_starProjection_complement_eq_zero {P : 𝕄} (hP : IsStarProjection P)
    (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) P x)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) y) = 0 := by sorry
