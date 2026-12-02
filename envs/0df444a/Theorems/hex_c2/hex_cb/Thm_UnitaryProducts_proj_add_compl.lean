-- Prove2me | Theorems.hex_c2.hex_cb.Thm_UnitaryProducts_proj_add_compl
-- name    : UnitaryProducts.proj_add_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:05.055848+00:00
-- url     : https://prove2.me/theorems/c2cbf81d-1b97-5981-814b-bbf79ba658e4
-- title:
--   Unitary Products: proj add compl
-- statement:
--   The projectors of `S` and of its complement add up to the identity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L135-L138
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L135-L138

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

theorem UnitaryProducts.proj_add_compl (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    proj b ev S x + proj b ev Sᶜ x = x := by sorry
