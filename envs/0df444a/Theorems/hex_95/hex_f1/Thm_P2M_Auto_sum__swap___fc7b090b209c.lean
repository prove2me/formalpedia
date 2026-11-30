-- Prove2me | Theorems.hex_95.hex_f1.Thm_P2M_Auto_sum__swap___fc7b090b209c
-- name    : P2M_Auto_sum__swap___fc7b090b209c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:22:39.48514+00:00
-- url     : https://prove2.me/theorems/95f14938-41e0-55e7-afeb-3addde78d07e
-- title:
--   P2 M Auto sum  swap   fc7b090b209c: P2 M Auto sum  swap   fc7b090b209c
-- statement:
--   Swapping the first two of three nested summation indices.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L794-L795
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L794-L795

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

theorem P2M_Auto_sum__swap___fc7b090b209c {N : ℕ} (W : Fin N → Fin N → Fin N → ℝ) :
    (∑ j, ∑ k, ∑ l, W j k l) = ∑ j, ∑ k, ∑ l, W k j l := by sorry

alias «Auto».«sum₃_swap₁₂» := P2M_Auto_sum__swap___fc7b090b209c
