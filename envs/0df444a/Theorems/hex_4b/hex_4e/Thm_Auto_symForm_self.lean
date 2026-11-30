-- Prove2me | Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
-- name    : Auto.symForm_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:40.962309+00:00
-- url     : https://prove2.me/theorems/4b4ead16-eaea-511b-bbfa-f5cab8814cdd
-- title:
--   Auto: sym Form self
-- statement:
--   The Auto construction uses the sym Form self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L523-L525
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L523-L525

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

theorem Auto.symForm_self {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    symForm f i i x = 0 := by sorry
