-- Prove2me | Theorems.hex_55.hex_5a.Thm_UnitaryProducts_norm_sq_shift_proj
-- name    : UnitaryProducts.norm_sq_shift_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:51.064015+00:00
-- url     : https://prove2.me/theorems/555a217b-06b5-54b2-8cbe-e29bcd591ad5
-- title:
--   Unitary Products: norm sq shift proj
-- statement:
--   `‖(T - m) P_S x‖² = ∑_{ev i ∈ S} (ev i - m)² |⟪b i, x⟫|²` for `T` diagonal in `b`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L189-L199
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L189-L199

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

theorem UnitaryProducts.norm_sq_shift_proj {m : ℝ} (hT : IsDiag b ev T) (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin
    d))) :
    ‖(T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) (proj b ev S x)‖ ^ 2
      = ∑ i ∈ idx ev S, (ev i - m) ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by sorry
