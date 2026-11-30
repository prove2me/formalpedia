-- Prove2me | Theorems.hex_9c.hex_b8.Thm_Auto_psiL1_le_seven_halves
-- name    : Auto.psiL1_le_seven_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:03:06.382142+00:00
-- url     : https://prove2.me/theorems/9cb8195b-ac25-4653-a6b2-c0ce2e9a5d80
-- title:
--   Auto: psi L1 le seven halves
-- statement:
--   The Fourier cutoff in Theorem 1.4 has `L¹` norm at most `7/2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L325-L369
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/Theorems.lean#L325-L369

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

theorem Auto.psiL1_le_seven_halves : psiL1 ≤ 7 / 2 := by sorry
