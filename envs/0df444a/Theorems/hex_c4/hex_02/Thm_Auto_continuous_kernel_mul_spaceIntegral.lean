-- Prove2me | Theorems.hex_c4.hex_02.Thm_Auto_continuous_kernel_mul_spaceIntegral
-- name    : Auto.continuous_kernel_mul_spaceIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:48:28.342775+00:00
-- url     : https://prove2.me/theorems/c402571c-52da-5dde-a4ac-287e054740a8
-- title:
--   Auto: continuous kernel mul space Integral
-- statement:
--   The Auto construction uses the continuous kernel mul space Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1785-L1798
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1785-L1798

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

theorem Auto.continuous_kernel_mul_spaceIntegral {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Continuous fun θ : ℝ ↦ |hilbertKernel N θ| *
      ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ := by sorry
