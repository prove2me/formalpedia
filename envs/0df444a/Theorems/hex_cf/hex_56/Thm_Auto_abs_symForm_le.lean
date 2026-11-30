-- Prove2me | Theorems.hex_cf.hex_56.Thm_Auto_abs_symForm_le
-- name    : Auto.abs_symForm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:17:31.33631+00:00
-- url     : https://prove2.me/theorems/cf567f9f-baca-5e5c-9a82-dd255d4b07a3
-- title:
--   Auto: abs sym Form le
-- statement:
--   Pointwise bound on the symmetric form.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L721-L728
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L721-L728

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

theorem Auto.abs_symForm_le {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) :
    |symForm f i j x| ≤ ‖f i x‖ * ‖f j x‖ := by sorry
