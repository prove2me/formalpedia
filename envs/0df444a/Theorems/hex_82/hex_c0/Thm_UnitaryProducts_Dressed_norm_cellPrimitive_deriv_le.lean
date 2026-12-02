-- Prove2me | Theorems.hex_82.hex_c0.Thm_UnitaryProducts_Dressed_norm_cellPrimitive_deriv_le
-- name    : UnitaryProducts.Dressed.norm_cellPrimitive_deriv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:06.843986+00:00
-- url     : https://prove2.me/theorems/82c0c427-ee5d-5196-901a-5f9234d56249
-- title:
--   Dressed: norm cell Primitive deriv le
-- statement:
--   The frozen conjugate in the primitive has speed at most the scalar sawtooth.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L157-L160
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L157-L160

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory UnitaryProducts UnitaryProducts.Corrector Real
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Dressed.norm_cellPrimitive_deriv_le (h D : 𝕄) (hh : h.IsHermitian) (t : ℝ) :
    ‖deriv (cellPrimitive h D) t‖ ≤ |t-1/2| * ‖D‖ := by sorry
