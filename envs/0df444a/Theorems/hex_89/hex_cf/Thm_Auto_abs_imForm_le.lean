-- Prove2me | Theorems.hex_89.hex_cf.Thm_Auto_abs_imForm_le
-- name    : Auto.abs_imForm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:08:24.066204+00:00
-- url     : https://prove2.me/theorems/89cfe460-5958-5748-b052-483a26077e23
-- title:
--   Auto: abs im Form le
-- statement:
--   The Auto construction uses the abs im Form le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L444-L448
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L444-L448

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

theorem Auto.abs_imForm_le {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) :
    |imForm f i j x| ≤ ‖f i x‖ * ‖f j x‖ := by sorry
