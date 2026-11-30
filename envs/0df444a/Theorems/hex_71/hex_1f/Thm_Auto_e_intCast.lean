-- Prove2me | Theorems.hex_71.hex_1f.Thm_Auto_e_intCast
-- name    : Auto.e_intCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:03:13.742002+00:00
-- url     : https://prove2.me/theorems/711f3218-80fb-55c2-89e4-fea56be77c4d
-- title:
--   Auto: e int Cast
-- statement:
--   `e` is periodic with period one, so `e k = 1` for every integer `k`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L52-L54
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L52-L54

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate

theorem Auto.e_intCast (k : ℤ) : e k = 1 := by sorry
