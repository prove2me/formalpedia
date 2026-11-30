-- Prove2me | Theorems.hex_66.hex_3f.Thm_Auto_symForm_comm
-- name    : Auto.symForm_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:51.336356+00:00
-- url     : https://prove2.me/theorems/663f805b-6d80-55d0-8e1e-74c895c296e1
-- title:
--   Auto: sym Form comm
-- statement:
--   The Auto construction uses the sym Form comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L515-L521
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L515-L521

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

theorem Auto.symForm_comm {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) :
    symForm f i j x = symForm f j i x := by sorry
