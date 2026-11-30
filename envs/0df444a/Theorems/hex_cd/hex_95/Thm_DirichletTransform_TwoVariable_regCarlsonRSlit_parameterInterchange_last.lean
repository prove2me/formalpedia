-- Prove2me | Theorems.hex_cd.hex_95.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_parameterInterchange_last
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_parameterInterchange_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:20:31.315264+00:00
-- url     : https://prove2.me/theorems/cd95a3f6-3066-5ab0-bc0e-6b5d7261aeb0
-- title:
--   Two Variable: reg Carlson RSlit parameter Interchange last
-- statement:
--   The second form of the exponent-parameter interchange, normalized at the last node.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L248-L256
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L248-L256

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

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_parameterInterchange_last (t u v : ℂ) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonRSlit t (pair u v) (pair x y) =
      y ^ t * regCarlsonRSlit (-u) (pair (-t) (u + v + t)) (pair (x / y) 1) := by sorry
