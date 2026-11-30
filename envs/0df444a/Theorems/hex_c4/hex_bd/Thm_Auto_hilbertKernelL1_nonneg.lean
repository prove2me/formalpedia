-- Prove2me | Theorems.hex_c4.hex_bd.Thm_Auto_hilbertKernelL1_nonneg
-- name    : Auto.hilbertKernelL1_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:50.537899+00:00
-- url     : https://prove2.me/theorems/c4bd0e61-2220-59e2-857f-e8dee4558b98
-- title:
--   Auto: hilbert Kernel L1 nonneg
-- statement:
--   The Auto construction uses the hilbert Kernel L1 nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L299-L300
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L299-L300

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

theorem Auto.hilbertKernelL1_nonneg (N : ℕ) : 0 ≤ hilbertKernelL1 N := by sorry
