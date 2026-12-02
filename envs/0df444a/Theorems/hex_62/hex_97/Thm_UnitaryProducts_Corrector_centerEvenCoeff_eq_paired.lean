-- Prove2me | Theorems.hex_62.hex_97.Thm_UnitaryProducts_Corrector_centerEvenCoeff_eq_paired
-- name    : UnitaryProducts.Corrector.centerEvenCoeff_eq_paired
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:31.296594+00:00
-- url     : https://prove2.me/theorems/6297af36-b971-501a-ac57-303307b2598b
-- title:
--   Corrector: center Even Coeff eq paired
-- statement:
--   Consecutive pairing expresses each alternating coefficient as a sum of
--   positive differences, exactly the sign argument in Lemma A.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L188-L207
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L188-L207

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
set_option maxHeartbeats 800000

theorem UnitaryProducts.Corrector.centerEvenCoeff_eq_paired (k : ℕ) :
    centerEvenCoeff k = ∑' m : ℕ,
      (2 / (2 * π * (2 * m + 1 : ℝ)) ^ (2 * k + 2) -
        2 / (2 * π * (2 * m + 2 : ℝ)) ^ (2 * k + 2)) := by sorry
