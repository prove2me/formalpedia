-- Prove2me | Theorems.hex_8c.hex_2e.Thm_Auto_integral_sq_deriv_psi_le
-- name    : Auto.integral_sq_deriv_psi_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:01:14.350413+00:00
-- url     : https://prove2.me/theorems/8c2ee59a-6743-584f-b428-5c6b2dd5b276
-- title:
--   Auto: integral sq deriv psi le
-- statement:
--   The derivative energy of the cone cutoff is at most `96`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L216-L254
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L216-L254

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]

theorem Auto.integral_sq_deriv_psi_le : (∫ x : ℝ, deriv psi x ^ 2) ≤ 96 := by sorry
