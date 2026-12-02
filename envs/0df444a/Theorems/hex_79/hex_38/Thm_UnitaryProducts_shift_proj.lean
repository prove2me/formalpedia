-- Prove2me | Theorems.hex_79.hex_38.Thm_UnitaryProducts_shift_proj
-- name    : UnitaryProducts.shift_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:17.100166+00:00
-- url     : https://prove2.me/theorems/79385262-fad8-5d3c-81dd-8616ddd871c6
-- title:
--   Unitary Products: shift proj
-- statement:
--   `T - m` commutes with `proj b ev S` when `T` is diagonal in `b`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L180-L185
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L180-L185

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
variable {T : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
open Classical

theorem UnitaryProducts.shift_proj {m : ℝ} (hT : IsDiag b ev T) (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    (T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) (proj b ev S x)
      = proj b ev S ((T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) x) := by sorry
