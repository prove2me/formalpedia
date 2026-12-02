-- Prove2me | Theorems.hex_78.hex_37.Thm_UnitaryProducts_norm_comp_sub_comm
-- name    : UnitaryProducts.norm_comp_sub_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:28.0345+00:00
-- url     : https://prove2.me/theorems/78374b30-f9a9-516a-bd90-f7b1c2a8c21a
-- title:
--   Unitary Products: norm comp sub comm
-- statement:
--   Swapping the order of the difference inside a compression does not change its norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L353-L357
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L353-L357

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

theorem UnitaryProducts.norm_comp_sub_comm (Q P T T' : (EuclideanSpace ℂ (Fin d)) →L[ℂ]
    (EuclideanSpace ℂ (Fin d))) :
    ‖Q.comp ((T' - T).comp P)‖ = ‖Q.comp ((T - T').comp P)‖ := by sorry
