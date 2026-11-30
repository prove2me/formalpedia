-- Prove2me | Theorems.hex_ce.hex_a0.Thm_Auto_le_neg_Qform_of_far
-- name    : Auto.le_neg_Qform_of_far
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:22.009846+00:00
-- url     : https://prove2.me/theorems/cea0b41d-e0c1-5827-962d-3e8f2799a148
-- title:
--   Auto: le neg Qform of far
-- statement:
--   Between distinct caps the form is large and negative: the pointwise content of
--   **(3.9)**.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L195-L219
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L195-L219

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

theorem Auto.le_neg_Qform_of_far {w r t u r' t' u' : ℝ} (hw : 0 < w)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (hr' : 1 ≤ r') (hr'2 : r' ≤ 2)
    (hu : |u| ≤ w ^ 2) (hu' : |u'| ≤ w ^ 2) (htt : 10 * w ≤ |t - t'|) :
    98 * w ^ 2 ≤ -Qform (Phi r t u - Phi r' t' u') := by sorry
