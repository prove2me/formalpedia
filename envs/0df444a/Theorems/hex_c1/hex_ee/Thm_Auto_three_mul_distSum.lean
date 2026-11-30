-- Prove2me | Theorems.hex_c1.hex_ee.Thm_Auto_three_mul_distSum
-- name    : Auto.three_mul_distSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:09.462579+00:00
-- url     : https://prove2.me/theorems/c1eefcb0-e064-54c1-874b-d4528f1fd5c1
-- title:
--   Auto: three mul dist Sum
-- statement:
--   **Averaging identity.** Three copies of the distinct-quadruple sum assemble the three
--   pairings, so the distinct-quadruple sum is one third of the pairing sum.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L835-L848
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L835-L848

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem Auto.three_mul_distSum {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    3 * distSum f x = ∑ i, ∑ j, ∑ k, ∑ l,
      if Distinct4 i j k l then pairingSum f i j k l x else 0 := by sorry
