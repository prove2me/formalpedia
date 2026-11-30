-- Prove2me | Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
-- name    : Auto.continuous_hilbertKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:41.551709+00:00
-- url     : https://prove2.me/theorems/c69ea22f-b28b-5168-8d9d-cef5f7299e2e
-- title:
--   Auto: continuous hilbert Kernel
-- statement:
--   The kernel is continuous.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L195-L197
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L195-L197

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

theorem Auto.continuous_hilbertKernel (N : ℕ) : Continuous (hilbertKernel N) := by sorry
