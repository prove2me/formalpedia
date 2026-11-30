-- Prove2me | Theorems.hex_ba.hex_60.Thm_DirichletTransform_TwoVariable_sq_mem_slitPlane_of_re_pos
-- name    : DirichletTransform.TwoVariable.sq_mem_slitPlane_of_re_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:31:27.255612+00:00
-- url     : https://prove2.me/theorems/ba60b969-73be-585a-aba8-3feb8f0a8108
-- title:
--   Two Variable: sq mem slit Plane of re pos
-- statement:
--   Squaring a right-half-plane number can leave that half-plane but not the slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSlit.lean#L44-L45
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSlit.lean#L44-L45

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_05.hex_84.Def_Carlson_TwoVariable_QuadraticSlit
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.sq_mem_slitPlane_of_re_pos {x : ℂ} (hx : 0 < x.re) : x ^ 2 ∈ slitPlane := by sorry
