-- Prove2me | Theorems.hex_94.hex_14.Thm_UnitaryProducts_norm_compression_sub_comm
-- name    : UnitaryProducts.norm_compression_sub_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:12:22.304991+00:00
-- url     : https://prove2.me/theorems/941478ea-3b7f-4fa5-a6d2-27d47c6d470b
-- title:
--   Unitary Products: norm compression sub comm
-- statement:
--   Swapping the order of the difference in a matrix compression does not change its norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L385-L386
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L385-L386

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

theorem UnitaryProducts.norm_compression_sub_comm (Q X Y P : 𝕄) : ‖Q * (X - Y) * P‖ = ‖Q * (Y - X) * P‖ := by sorry
