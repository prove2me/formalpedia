-- Prove2me | Theorems.hex_7f.hex_79.Thm_Auto_hilbertKernel_one_sub
-- name    : Auto.hilbertKernel_one_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:58:25.139333+00:00
-- url     : https://prove2.me/theorems/7f792a00-454f-5308-b6e6-e5b6a5b3ba6b
-- title:
--   Auto: hilbert Kernel one sub
-- statement:
--   Reflection symmetry `K(1 - θ) = -K(θ)`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L200-L207
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L200-L207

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

theorem Auto.hilbertKernel_one_sub (N : ℕ) (θ : ℝ) :
    hilbertKernel N (1 - θ) = -hilbertKernel N θ := by sorry
