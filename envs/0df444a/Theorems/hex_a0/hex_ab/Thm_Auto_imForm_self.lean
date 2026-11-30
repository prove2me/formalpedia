-- Prove2me | Theorems.hex_a0.hex_ab.Thm_Auto_imForm_self
-- name    : Auto.imForm_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:58.038309+00:00
-- url     : https://prove2.me/theorems/a0ab7e77-0000-52d2-8f93-ea60d844c6f1
-- title:
--   Auto: im Form self
-- statement:
--   The Auto construction uses the im Form self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L440-L442
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L440-L442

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

theorem Auto.imForm_self {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) : imForm f i i x = 0 := by sorry
