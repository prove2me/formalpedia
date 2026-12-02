-- Prove2me | Theorems.hex_6d.hex_a2.Thm_UnitaryProducts_commute_specProj
-- name    : UnitaryProducts.commute_specProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:20.612876+00:00
-- url     : https://prove2.me/theorems/6da21bd7-45f1-53b1-80e7-38ed345942be
-- title:
--   Unitary Products: commute spec Proj
-- statement:
--   A spectral projector of `A` commutes with `A`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L34-L41
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L34-L41

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open Classical

theorem UnitaryProducts.commute_specProj {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) :
    Commute (specProj hA S) A := by sorry
