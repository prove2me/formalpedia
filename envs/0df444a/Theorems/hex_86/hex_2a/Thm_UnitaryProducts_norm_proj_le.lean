-- Prove2me | Theorems.hex_86.hex_2a.Thm_UnitaryProducts_norm_proj_le
-- name    : UnitaryProducts.norm_proj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:02.631957+00:00
-- url     : https://prove2.me/theorems/862abe4f-c244-5ebe-9d70-95943d6f1b24
-- title:
--   Unitary Products: norm proj le
-- statement:
--   `proj b ev S` is a contraction.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L128-L131
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L128-L131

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

theorem UnitaryProducts.norm_proj_le (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) : ‖proj b ev S x‖ ≤ ‖x‖ := by sorry
