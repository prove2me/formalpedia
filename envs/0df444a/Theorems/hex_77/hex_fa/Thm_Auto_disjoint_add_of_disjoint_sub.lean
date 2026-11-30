-- Prove2me | Theorems.hex_77.hex_fa.Thm_Auto_disjoint_add_of_disjoint_sub
-- name    : Auto.disjoint_add_of_disjoint_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:14.2464+00:00
-- url     : https://prove2.me/theorems/77fa36a6-6c56-5da1-a028-0900eb7df688
-- title:
--   Auto: disjoint add of disjoint sub
-- statement:
--   Disjointness of the two sums is the same as (3.9) for the differences.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L664-L677
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L664-L677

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
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap

theorem Auto.disjoint_add_of_disjoint_sub {V : Type*} [AddCommGroup V] {S J K : Set V}
    (h : Disjoint (S - S) (K - J)) : Disjoint (S + J) (S + K) := by sorry
