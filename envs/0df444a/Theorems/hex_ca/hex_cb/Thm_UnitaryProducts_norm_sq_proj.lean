-- Prove2me | Theorems.hex_ca.hex_cb.Thm_UnitaryProducts_norm_sq_proj
-- name    : UnitaryProducts.norm_sq_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:33.056282+00:00
-- url     : https://prove2.me/theorems/cacb7335-f07d-52be-8dcf-3e8bdb332b2d
-- title:
--   Unitary Products: norm sq proj
-- statement:
--   Pythagoras for `proj b ev S x`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L114-L116
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L114-L116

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

theorem UnitaryProducts.norm_sq_proj (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    ‖proj b ev S x‖ ^ 2 = ∑ i ∈ idx ev S, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by sorry
