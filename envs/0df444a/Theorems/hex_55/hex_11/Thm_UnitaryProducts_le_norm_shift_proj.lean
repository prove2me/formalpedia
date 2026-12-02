-- Prove2me | Theorems.hex_55.hex_11.Thm_UnitaryProducts_le_norm_shift_proj
-- name    : UnitaryProducts.le_norm_shift_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:19.845372+00:00
-- url     : https://prove2.me/theorems/551171b0-1e54-5c56-bfb6-700ff68e290e
-- title:
--   Unitary Products: le norm shift proj
-- statement:
--   Eigenvalues in `S` at least `c` from `m`: `c ‖P_S x‖ ≤ ‖(T - m) P_S x‖`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L216-L225
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L216-L225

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

theorem UnitaryProducts.le_norm_shift_proj {m c : ℝ} (hc : 0 ≤ c) (hT : IsDiag b ev T) {S : Set ℝ}
    (hS : ∀ i, ev i ∈ S → c ≤ |ev i - m|) (x : (EuclideanSpace ℂ (Fin d))) :
    c * ‖proj b ev S x‖ ≤ ‖(T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)))
      (proj b ev S x)‖ := by sorry
