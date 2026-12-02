-- Prove2me | Theorems.hex_6d.hex_5a.Thm_UnitaryProducts_Corrector_summable_centerCoeff_power
-- name    : UnitaryProducts.Corrector.summable_centerCoeff_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:16.482704+00:00
-- url     : https://prove2.me/theorems/6d5a0075-326b-5ae3-b70e-90c1afb1d92d
-- title:
--   Corrector: summable center Coeff power
-- statement:
--   The center series has radius at least `2π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L280-L288
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L280-L288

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

theorem UnitaryProducts.Corrector.summable_centerCoeff_power {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun n : ℕ ↦ centerCoeff n * x ^ n) := by sorry
