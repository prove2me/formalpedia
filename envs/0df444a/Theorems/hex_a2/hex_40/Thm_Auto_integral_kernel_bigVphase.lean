-- Prove2me | Theorems.hex_a2.hex_40.Thm_Auto_integral_kernel_bigVphase
-- name    : Auto.integral_kernel_bigVphase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:14.223323+00:00
-- url     : https://prove2.me/theorems/a2404229-bbaa-5c93-a3da-6d2d2422be3a
-- title:
--   Auto: integral kernel big Vphase
-- statement:
--   **Page 9's identity**: the truncated Hilbert kernel converts `V(θ)` into the real part
--   that controls `|∑ f_n|^2 - S^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1977-L2033
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1977-L2033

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
omit [MeasurableSpace α]

theorem Auto.integral_kernel_bigVphase {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    (∫ θ in (0:ℝ)..1, hilbertKernel N θ * bigVphase f θ x)
      = ‖∑ n, f n x‖ ^ 2 - sqFun f x ^ 2 := by sorry
