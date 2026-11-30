-- Prove2me | Theorems.hex_d5.hex_02.Thm_Auto_integral_kernel_mul_im
-- name    : Auto.integral_kernel_mul_im
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:09:18.77336+00:00
-- url     : https://prove2.me/theorems/d50283da-2709-4f5b-8da1-3322fc8805d6
-- title:
--   Auto: integral kernel mul im
-- statement:
--   Recovering the real part: `∫₀¹ K(θ) Im(e(kθ) z) dθ = -sgn(k) Re z` for `|k| < N`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1908-L1927
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1908-L1927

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

theorem Auto.integral_kernel_mul_im (N : ℕ) (k : ℤ) (hk : k.natAbs < N) (z : ℂ) :
    (∫ θ in (0:ℝ)..1, hilbertKernel N θ * (eZ k θ * z).im)
      = -(k.sign : ℝ) * z.re := by sorry
