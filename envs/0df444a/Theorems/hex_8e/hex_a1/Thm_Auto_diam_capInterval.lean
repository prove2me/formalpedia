-- Prove2me | Theorems.hex_8e.hex_a1.Thm_Auto_diam_capInterval
-- name    : Auto.diam_capInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:40.358388+00:00
-- url     : https://prove2.me/theorems/8ea14671-829f-49e0-9218-fbbed1c8b59f
-- title:
--   Auto: diam cap Interval
-- statement:
--   The Auto construction uses the diam cap Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L312-L316
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L312-L316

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

theorem Auto.diam_capInterval {w t : ℝ} (_hw : 0 < w) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t, |s - s'| ≤ w := by sorry
