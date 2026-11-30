-- Prove2me | Theorems.hex_c0.hex_36.Thm_Auto_Qform_Phi_sub
-- name    : Auto.Qform_Phi_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:12:04.034532+00:00
-- url     : https://prove2.me/theorems/c0368721-2fd0-52d9-bd80-1c0da2094ab3
-- title:
--   Auto: Qform Phi sub
-- statement:
--   **(3.6)**: `Q(Φ(r,t,u) - Φ(r',t',u')) = -r r' (t - t')² + (r - r')(u - u')`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L163-L167
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L163-L167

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

theorem Auto.Qform_Phi_sub (r t u r' t' u' : ℝ) :
    Qform (Phi r t u - Phi r' t' u') = -(r * r') * (t - t') ^ 2 + (r - r') * (u - u') := by sorry
