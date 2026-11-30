-- Prove2me | Theorems.hex_b3.hex_aa.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_normalize_first
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_normalize_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:27:55.551616+00:00
-- url     : https://prove2.me/theorems/b3aa7fec-1f5e-59c5-ae5f-237a11632abb
-- title:
--   Two Variable: reg Carlson RSlit normalize first
-- statement:
--   Normalize the first node, with branch control for arbitrary right-half-plane nodes.
--   The normalized second node need only belong to the slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L147-L204
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L147-L204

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

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_normalize_first (t : ℂ) (b : Fin 2 → ℂ) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonRSlit t b (pair x y) = x ^ t * regCarlsonRSlit t b (pair 1 (y / x)) := by sorry
