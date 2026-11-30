-- Prove2me | Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
-- name    : Auto.psiScaled_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:01:46.015051+00:00
-- url     : https://prove2.me/theorems/5b2570ff-a36b-5a31-b5bc-56b5d9f47174
-- title:
--   Auto: psi Scaled apply
-- statement:
--   The Auto construction uses the psi Scaled apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L914-L914
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L914-L914

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff

theorem Auto.psiScaled_apply (s : ℕ) (x : ℝ) : psiScaled s x = psiScaledFun s x := by sorry

attribute [defeq] Auto.psiScaled_apply
