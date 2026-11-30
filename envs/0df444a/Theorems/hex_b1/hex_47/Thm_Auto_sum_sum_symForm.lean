-- Prove2me | Theorems.hex_b1.hex_47.Thm_Auto_sum_sum_symForm
-- name    : Auto.sum_sum_symForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:59.161763+00:00
-- url     : https://prove2.me/theorems/b147467b-b613-53db-b431-5d06b423b851
-- title:
--   Auto: sum sum sym Form
-- statement:
--   Half the total mass of the symmetric form is the sum over ordered pairs.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L551-L553
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L551-L553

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

theorem Auto.sum_sum_symForm {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    ∑ i, ∑ j, symForm f i j x = ∑ i, rowSum f i x := by sorry
