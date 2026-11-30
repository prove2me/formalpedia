-- Prove2me | Theorems.hex_64.hex_30.Thm_Auto_hilbertKernel_eq_sum_e
-- name    : Auto.hilbertKernel_eq_sum_e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:58:17.695471+00:00
-- url     : https://prove2.me/theorems/6430aa88-13e1-588c-bb6f-b052be9d6e0c
-- title:
--   Auto: hilbert Kernel eq sum e
-- statement:
--   The kernel written through the characters `e`: `K(θ) = i ∑_{n=1}^{N-1} (e(nθ) - e(-nθ))`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L108-L128
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L108-L128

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

theorem Auto.hilbertKernel_eq_sum_e (N : ℕ) (θ : ℝ) :
    (hilbertKernel N θ : ℂ) = I * ∑ n ∈ Finset.Ico 1 N, (e (n * θ) - e (-(n * θ))) := by sorry
