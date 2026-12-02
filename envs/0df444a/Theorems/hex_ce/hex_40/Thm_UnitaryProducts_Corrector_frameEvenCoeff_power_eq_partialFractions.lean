-- Prove2me | Theorems.hex_ce.hex_40.Thm_UnitaryProducts_Corrector_frameEvenCoeff_power_eq_partialFractions
-- name    : UnitaryProducts.Corrector.frameEvenCoeff_power_eq_partialFractions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:01.380171+00:00
-- url     : https://prove2.me/theorems/ce40f9fb-21be-5027-8b77-bab02f767a71
-- title:
--   Corrector: frame Even Coeff power eq partial Fractions
-- statement:
--   Summing the geometric expansions recovers the cotangent partial fractions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L126-L140
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L126-L140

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

theorem UnitaryProducts.Corrector.frameEvenCoeff_power_eq_partialFractions {x : ℝ} (hx : |x| < 2 * π) :
    (∑' k : ℕ, frameEvenCoeff k * x ^ (2 * k)) =
      ∑' m : ℕ, 2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2) := by sorry
