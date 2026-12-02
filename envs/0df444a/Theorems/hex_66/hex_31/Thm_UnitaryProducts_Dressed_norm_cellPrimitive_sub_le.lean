-- Prove2me | Theorems.hex_66.hex_31.Thm_UnitaryProducts_Dressed_norm_cellPrimitive_sub_le
-- name    : UnitaryProducts.Dressed.norm_cellPrimitive_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:59.219854+00:00
-- url     : https://prove2.me/theorems/6631ae0f-8860-597b-9538-ed4e513a521e
-- title:
--   Dressed: norm cell Primitive sub le
-- statement:
--   Primitive increments on one side of the center are bounded by the trapezoid area.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L163-L178
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L163-L178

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

theorem UnitaryProducts.Dressed.norm_cellPrimitive_sub_le (h D : 𝕄) (hh : h.IsHermitian) (a b : ℝ)
    (hab : 1 / 2 ≤ min a b ∨ max a b ≤ 1 / 2) :
    ‖cellPrimitive h D b - cellPrimitive h D a‖ ≤
      (|a - 1 / 2| + |b - 1 / 2|) * |b - a| / 2 * ‖D‖ := by sorry
