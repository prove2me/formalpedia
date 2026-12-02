-- Prove2me | Theorems.hex_4c.hex_10.Thm_UnitaryProducts_Corrector_summable_partialFraction_power
-- name    : UnitaryProducts.Corrector.summable_partialFraction_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:15.569548+00:00
-- url     : https://prove2.me/theorems/4c102618-7042-5767-b2fe-cddb270d7ae1
-- title:
--   Corrector: summable partial Fraction power
-- statement:
--   Absolute convergence allows the pole sum and the Taylor sum to be interchanged.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L111-L123
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L111-L123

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

theorem UnitaryProducts.Corrector.summable_partialFraction_power {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun p : ℕ × ℕ ↦
      2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) * x ^ (2 * p.1)) := by sorry
