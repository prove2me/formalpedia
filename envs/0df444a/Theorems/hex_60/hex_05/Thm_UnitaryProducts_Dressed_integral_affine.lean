-- Prove2me | Theorems.hex_60.hex_05.Thm_UnitaryProducts_Dressed_integral_affine
-- name    : UnitaryProducts.Dressed.integral_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:37.890585+00:00
-- url     : https://prove2.me/theorems/600530b7-6bc3-5f73-84aa-a91bef6678a3
-- title:
--   Dressed: integral affine
-- statement:
--   Integrating the affine sawtooth on either side of its zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L34-L39
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L34-L39

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Theorems.hex_b9.hex_4d.Thm_UnitaryProducts_integral_affine

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Dressed
open Real Set MeasureTheory

theorem UnitaryProducts.Dressed.integral_affine (a b c k : ℝ) :
    (∫ t in a..b, (t-c)*k) = ((b-c)^2/2-(a-c)^2/2)*k := by sorry
