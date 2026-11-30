-- Prove2me | Theorems.hex_4d.hex_19.Thm_Auto_hilbertKernel_eq_neg_two_mul_im
-- name    : Auto.hilbertKernel_eq_neg_two_mul_im
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:59:19.015266+00:00
-- url     : https://prove2.me/theorems/4d191924-6404-5bca-88c3-8c8b4675e8d9
-- title:
--   Auto: hilbert Kernel eq neg two mul im
-- statement:
--   The kernel is the imaginary part of a geometric sum of characters.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L210-L217
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L210-L217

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

theorem Auto.hilbertKernel_eq_neg_two_mul_im (N : ℕ) (θ : ℝ) :
    hilbertKernel N θ = -2 * (∑ n ∈ Finset.Ico 1 N, e (n * θ)).im := by sorry
