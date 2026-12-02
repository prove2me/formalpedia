-- Prove2me | Theorems.hex_7c.hex_86.Thm_UnitaryProducts_norm_shift_proj_le
-- name    : UnitaryProducts.norm_shift_proj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:19.687785+00:00
-- url     : https://prove2.me/theorems/7c86e86f-86c2-5497-b853-bf2fa5f89c04
-- title:
--   Unitary Products: norm shift proj le
-- statement:
--   Eigenvalues in `S` within `c` of `m`: `‖(T - m) P_S x‖ ≤ c ‖P_S x‖`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L203-L212
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L203-L212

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

theorem UnitaryProducts.norm_shift_proj_le {m c : ℝ} (hc : 0 ≤ c) (hT : IsDiag b ev T) {S : Set ℝ}
    (hS : ∀ i, ev i ∈ S → |ev i - m| ≤ c) (x : (EuclideanSpace ℂ (Fin d))) :
    ‖(T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) (proj b ev S x)‖ ≤ c *
      ‖proj b ev S x‖ := by sorry
