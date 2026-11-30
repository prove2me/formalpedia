-- Prove2me | Theorems.hex_69.hex_ce.Thm_Auto_intervalIntegrable_abs_hilbertKernel
-- name    : Auto.intervalIntegrable_abs_hilbertKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:04:31.833471+00:00
-- url     : https://prove2.me/theorems/69ce2ca9-9fd1-5aa7-8df4-34968b8528f4
-- title:
--   Auto: interval Integrable abs hilbert Kernel
-- statement:
--   The Auto construction uses the interval Integrable abs hilbert Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L295-L297
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L295-L297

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

theorem Auto.intervalIntegrable_abs_hilbertKernel (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ |hilbertKernel N θ|) volume a b := by sorry
