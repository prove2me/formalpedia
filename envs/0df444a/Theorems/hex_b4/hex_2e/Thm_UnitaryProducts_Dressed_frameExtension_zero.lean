-- Prove2me | Theorems.hex_b4.hex_2e.Thm_UnitaryProducts_Dressed_frameExtension_zero
-- name    : UnitaryProducts.Dressed.frameExtension_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:36.905616+00:00
-- url     : https://prove2.me/theorems/b42e8254-fe88-5517-b6a7-76192a084826
-- title:
--   Dressed: frame Extension zero
-- statement:
--   The left endpoint is the prescribed frame value.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicFrameDecomposition.lean#L48-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicFrameDecomposition.lean#L48-L50

module
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Dressed.frameExtension_zero (h D Ybar : 𝕄) : frameExtension h D Ybar 0 = Ybar := by sorry
