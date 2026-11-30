-- Prove2me | Theorems.hex_7f.hex_3f.Thm_Auto_sqfct_eq_sqFun
-- name    : Auto.sqfct_eq_sqFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:52:59.173519+00:00
-- url     : https://prove2.me/theorems/7f3f97e5-718e-5663-bee0-f47cc0d3605f
-- title:
--   Auto: sqfct eq sq Fun
-- statement:
--   The finite square function in `Defs.lean` equals the one used in the CDW proof.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L33-L36
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L33-L36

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
omit [MeasurableSpace α]

theorem Auto.sqfct_eq_sqFun {N : ℕ} (f : Fin N → α → ℂ) :
    Superorthogonal.sqfct f = sqFun f := by sorry
