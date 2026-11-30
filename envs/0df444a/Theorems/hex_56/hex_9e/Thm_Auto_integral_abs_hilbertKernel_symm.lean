-- Prove2me | Theorems.hex_56.hex_9e.Thm_Auto_integral_abs_hilbertKernel_symm
-- name    : Auto.integral_abs_hilbertKernel_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:04:56.040814+00:00
-- url     : https://prove2.me/theorems/569e8886-98f9-4824-b028-a13bc1ab5e6a
-- title:
--   Auto: integral abs hilbert Kernel symm
-- statement:
--   Reflection halves the integral: `∫_{1/2}^1 |K| = ∫_0^{1/2} |K|`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L303-L311
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L303-L311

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

theorem Auto.integral_abs_hilbertKernel_symm (N : ℕ) :
    (∫ θ in (1/2 : ℝ)..1, |hilbertKernel N θ|) = ∫ θ in (0:ℝ)..(1/2 : ℝ),
      |hilbertKernel N θ| := by sorry
