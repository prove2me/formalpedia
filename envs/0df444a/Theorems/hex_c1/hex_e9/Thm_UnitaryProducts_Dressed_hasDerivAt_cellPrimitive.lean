-- Prove2me | Theorems.hex_c1.hex_e9.Thm_UnitaryProducts_Dressed_hasDerivAt_cellPrimitive
-- name    : UnitaryProducts.Dressed.hasDerivAt_cellPrimitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:17.61492+00:00
-- url     : https://prove2.me/theorems/c1e9aa61-0903-5c1d-9513-9ff5a83eee1b
-- title:
--   Dressed: has Deriv At cell Primitive
-- statement:
--   The primitive has the sawtooth conjugate as derivative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L99-L106
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L99-L106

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

theorem UnitaryProducts.Dressed.hasDerivAt_cellPrimitive (h D : 𝕄) (t : ℝ) :
    HasDerivAt (cellPrimitive h D)
      ((t-1/2) • (evol h (-t) * D * evol h t)) t := by sorry
