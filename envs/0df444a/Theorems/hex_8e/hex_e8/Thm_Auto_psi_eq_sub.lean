-- Prove2me | Theorems.hex_8e.hex_e8.Thm_Auto_psi_eq_sub
-- name    : Auto.psi_eq_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:15:21.901017+00:00
-- url     : https://prove2.me/theorems/8ee89fd0-54a7-40fa-a32f-485554ddaad8
-- title:
--   Auto: psi eq sub
-- statement:
--   On the positive axis the one-sided factor is invisible.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L808-L811
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L808-L811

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

theorem Auto.psi_eq_sub {x : ℝ} (hx : 0 < x) : psi x = eta x - eta (2 * x) := by sorry
