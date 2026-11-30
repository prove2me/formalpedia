-- Prove2me | Theorems.hex_bc.hex_29.Thm_Auto_continuous_absKernel_mul_eZ
-- name    : Auto.continuous_absKernel_mul_eZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:41:16.599124+00:00
-- url     : https://prove2.me/theorems/bc29c0ee-d352-50f4-80bd-1feb218e8e71
-- title:
--   Auto: continuous abs Kernel mul e Z
-- statement:
--   The Auto construction uses the continuous abs Kernel mul e Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1503-L1505
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1503-L1505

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
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.continuous_absKernel_mul_eZ (N : ℕ) (k : ℤ) :
    Continuous fun θ : ℝ ↦ ((|hilbertKernel N θ| : ℝ) : ℂ) * eZ k θ := by sorry
