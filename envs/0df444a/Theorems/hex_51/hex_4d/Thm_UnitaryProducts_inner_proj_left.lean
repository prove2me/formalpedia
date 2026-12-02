-- Prove2me | Theorems.hex_51.hex_4d.Thm_UnitaryProducts_inner_proj_left
-- name    : UnitaryProducts.inner_proj_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:06.359326+00:00
-- url     : https://prove2.me/theorems/514d725e-3676-5e4c-a5a8-f7f9c70ab228
-- title:
--   Unitary Products: inner proj left
-- statement:
--   `proj b ev S` is symmetric.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L148-L153
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L148-L153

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

theorem UnitaryProducts.inner_proj_left (S : Set ℝ) (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪proj b ev S x, y⟫_ℂ = ⟪x, proj b ev S y⟫_ℂ := by sorry
