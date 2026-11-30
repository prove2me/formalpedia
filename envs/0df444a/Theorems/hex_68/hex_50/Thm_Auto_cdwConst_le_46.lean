-- Prove2me | Theorems.hex_68.hex_50.Thm_Auto_cdwConst_le_46
-- name    : Auto.cdwConst_le_46
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:03:08.393426+00:00
-- url     : https://prove2.me/theorems/6850d0bd-e3f7-4045-ab3c-5b29fa624d74
-- title:
--   Auto: cdw Const le 46
-- statement:
--   The absolute constant produced by the cone proof is at most `46`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L372-L387
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L372-L387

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
open FourierTransform SchwartzMap LineDeriv

theorem Auto.cdwConst_le_46 : cdwConst ≤ 46 := by sorry
