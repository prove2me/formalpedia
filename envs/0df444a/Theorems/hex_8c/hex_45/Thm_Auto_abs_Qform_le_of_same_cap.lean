-- Prove2me | Theorems.hex_8c.hex_45.Thm_Auto_abs_Qform_le_of_same_cap
-- name    : Auto.abs_Qform_le_of_same_cap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:25.000188+00:00
-- url     : https://prove2.me/theorems/8c459e64-3bde-56c7-9d08-0b84ba21d034
-- title:
--   Auto: abs Qform le of same cap
-- statement:
--   Within one cap the form is small: this is the pointwise content of **(3.7)**.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L170-L191
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L170-L191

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

theorem Auto.abs_Qform_le_of_same_cap {w r t u r' t' u' : ℝ} (_hw : 0 < w)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (hr' : 1 ≤ r') (hr'2 : r' ≤ 2)
    (hu : |u| ≤ w ^ 2) (hu' : |u'| ≤ w ^ 2) (htt : |t - t'| ≤ w) :
    |Qform (Phi r t u - Phi r' t' u')| ≤ 6 * w ^ 2 := by sorry
