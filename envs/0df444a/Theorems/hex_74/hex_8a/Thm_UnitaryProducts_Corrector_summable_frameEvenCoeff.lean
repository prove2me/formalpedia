-- Prove2me | Theorems.hex_74.hex_8a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff
-- name    : UnitaryProducts.Corrector.summable_frameEvenCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:02:52.15262+00:00
-- url     : https://prove2.me/theorems/748a4390-6f8b-5b53-8ce3-ccc23e1d7389
-- title:
--   Corrector: summable frame Even Coeff
-- statement:
--   Each even coefficient is a convergent positive inverse-power sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L29-L33
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L29-L33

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

theorem UnitaryProducts.Corrector.summable_frameEvenCoeff (k : ℕ) :
    Summable (fun m : ℕ ↦ 2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2)) := by sorry
