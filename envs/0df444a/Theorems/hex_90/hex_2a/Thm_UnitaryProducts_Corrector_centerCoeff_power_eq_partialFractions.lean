-- Prove2me | Theorems.hex_90.hex_2a.Thm_UnitaryProducts_Corrector_centerCoeff_power_eq_partialFractions
-- name    : UnitaryProducts.Corrector.centerCoeff_power_eq_partialFractions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:13.542839+00:00
-- url     : https://prove2.me/theorems/902a7fc4-291b-5700-bc00-c5a674857a23
-- title:
--   Corrector: center Coeff power eq partial Fractions
-- statement:
--   The center Taylor series is exactly the alternating cosecant partial fractions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L305-L344
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L305-L344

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

theorem UnitaryProducts.Corrector.centerCoeff_power_eq_partialFractions {x : ℝ} (hx : |x| < 2 * π) :
    (∑' n : ℕ, centerCoeff n * x ^ n) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2)) := by sorry
