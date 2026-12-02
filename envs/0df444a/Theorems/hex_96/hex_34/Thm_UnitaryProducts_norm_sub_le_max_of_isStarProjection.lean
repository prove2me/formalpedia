-- Prove2me | Theorems.hex_96.hex_34.Thm_UnitaryProducts_norm_sub_le_max_of_isStarProjection
-- name    : UnitaryProducts.norm_sub_le_max_of_isStarProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:38.958286+00:00
-- url     : https://prove2.me/theorems/9634166f-0e35-5720-95da-ddc061ea0843
-- title:
--   Unitary Products: norm sub le max of is Star Projection
-- statement:
--   The distance of two orthogonal projections is bounded by the larger directed leakage.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L422-L473
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L422-L473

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

theorem UnitaryProducts.norm_sub_le_max_of_isStarProjection {P Q : 𝕄}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖P - Q‖ ≤ max ‖(1 - Q) * P‖ ‖(1 - P) * Q‖ := by sorry
