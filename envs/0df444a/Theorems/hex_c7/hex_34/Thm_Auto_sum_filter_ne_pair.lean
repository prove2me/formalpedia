-- Prove2me | Theorems.hex_c7.hex_34.Thm_Auto_sum_filter_ne_pair
-- name    : Auto.sum_filter_ne_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:15.077515+00:00
-- url     : https://prove2.me/theorems/c734d157-d2d4-5eda-a148-2ca299b8a36e
-- title:
--   Auto: sum filter ne pair
-- statement:
--   Removing two distinct indices from a sum over `Fin N`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L565-L571
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L565-L571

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

theorem Auto.sum_filter_ne_pair {N : ℕ} {β : Type*} [AddCommGroup β] (F : Fin N → β)
    {i j : Fin N} (hij : i ≠ j) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), F k = (∑ k, F k) - F i - F j := by sorry
