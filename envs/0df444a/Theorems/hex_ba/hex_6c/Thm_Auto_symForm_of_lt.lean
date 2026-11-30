-- Prove2me | Theorems.hex_ba.hex_6c.Thm_Auto_symForm_of_lt
-- name    : Auto.symForm_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:21:43.321136+00:00
-- url     : https://prove2.me/theorems/ba6cc508-02db-52c2-8b9e-9eda1e6e1f86
-- title:
--   Auto: sym Form of lt
-- statement:
--   The Auto construction uses the sym Form of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L527-L529
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L527-L529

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

theorem Auto.symForm_of_lt {N : ℕ} (f : Fin N → α → ℂ) {i j : Fin N} (h : i < j) (x : α) :
    symForm f i j x = imForm f i j x := by sorry
