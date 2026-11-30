-- Prove2me | Theorems.hex_ba.hex_06.Thm_Auto_sqFun_nonneg
-- name    : Auto.sqFun_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:29.048293+00:00
-- url     : https://prove2.me/theorems/ba06b8af-0e43-586d-b17c-3e672c99c350
-- title:
--   Auto: sq Fun nonneg
-- statement:
--   The Auto construction uses the sq Fun nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L393-L394
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L393-L394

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

theorem Auto.sqFun_nonneg {N : ℕ} (f : Fin N → α → ℂ) (x : α) : 0 ≤ sqFun f x := by sorry
