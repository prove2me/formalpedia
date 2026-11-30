-- Prove2me | Theorems.hex_ab.hex_55.Thm_Auto_sub_bounds_capInterval
-- name    : Auto.sub_bounds_capInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:46:18.158745+00:00
-- url     : https://prove2.me/theorems/ab55503e-4e8c-5d7f-82f2-d8af02b2e6f2
-- title:
--   Auto: sub bounds cap Interval
-- statement:
--   The Auto construction uses the sub bounds cap Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L318-L330
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L318-L330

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

theorem Auto.sub_bounds_capInterval {w t t' : ℝ} (_hw : 0 < w) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t',
      |t - t'| - w ≤ |s - s'| ∧ |s - s'| ≤ |t - t'| + w := by sorry
