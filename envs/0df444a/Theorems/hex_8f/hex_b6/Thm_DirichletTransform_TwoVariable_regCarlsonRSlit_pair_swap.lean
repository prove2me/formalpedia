-- Prove2me | Theorems.hex_8f.hex_b6.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_pair_swap
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_pair_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:30:27.248155+00:00
-- url     : https://prove2.me/theorems/8fb6ff40-4079-5c35-ae9e-d828e5e3ac0d
-- title:
--   Two Variable: reg Carlson RSlit pair swap
-- statement:
--   Simultaneously swapping the two parameters and nodes on the slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L217-L245
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L217-L245

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_pair_swap (t u v : ℂ) {x y : ℂ}
    (hx : x ∈ slitPlane) (hy : y ∈ slitPlane) :
    regCarlsonRSlit t (pair v u) (pair y x) = regCarlsonRSlit t (pair u v) (pair x y) := by sorry
