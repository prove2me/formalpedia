-- Prove2me | Theorems.hex_aa.hex_b1.Thm_UnitaryProducts_Corrector_centerEvenCoeff_eq_frameEvenCoeff
-- name    : UnitaryProducts.Corrector.centerEvenCoeff_eq_frameEvenCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:08.869502+00:00
-- url     : https://prove2.me/theorems/aab1ed84-155c-5fa0-b2ad-52582ae64c90
-- title:
--   Corrector: center Even Coeff eq frame Even Coeff
-- statement:
--   Separating the even poles identifies the alternating coefficient.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L226-L254
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L226-L254

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.centerEvenCoeff_eq_frameEvenCoeff (k : ℕ) :
    centerEvenCoeff k = (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) * frameEvenCoeff k := by sorry
