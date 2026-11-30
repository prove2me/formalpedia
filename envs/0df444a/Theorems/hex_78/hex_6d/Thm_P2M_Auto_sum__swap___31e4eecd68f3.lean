-- Prove2me | Theorems.hex_78.hex_6d.Thm_P2M_Auto_sum__swap___31e4eecd68f3
-- name    : P2M_Auto_sum__swap___31e4eecd68f3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:23:36.475122+00:00
-- url     : https://prove2.me/theorems/786d8bbf-a752-5af0-83e1-c626c5cccb01
-- title:
--   P2 M Auto sum  swap   31e4eecd68f3: P2 M Auto sum  swap   31e4eecd68f3
-- statement:
--   Swapping the first and third of three nested summation indices.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L798-L803
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L798-L803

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

theorem P2M_Auto_sum__swap___31e4eecd68f3 {N : ℕ} (W : Fin N → Fin N → Fin N → ℝ) :
    (∑ j, ∑ k, ∑ l, W j k l) = ∑ j, ∑ k, ∑ l, W l k j := by sorry

alias «Auto».«sum₃_swap₁₃» := P2M_Auto_sum__swap___31e4eecd68f3
