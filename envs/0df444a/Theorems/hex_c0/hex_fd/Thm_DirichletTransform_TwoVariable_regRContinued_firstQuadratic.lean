-- Prove2me | Theorems.hex_c0.hex_fd.Thm_DirichletTransform_TwoVariable_regRContinued_firstQuadratic
-- name    : DirichletTransform.TwoVariable.regRContinued_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:14:24.8536+00:00
-- url     : https://prove2.me/theorems/c0fd8fe5-f24c-5a75-a479-b149a7737aae
-- title:
--   Two Variable: reg RContinued first Quadratic
-- statement:
--   First quadratic transformation, entire in both parameters, including exceptional
--   Gamma parameters. There are no convergence or non-pole hypotheses.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L104-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L104-L118

module
public import Definitions.hex_7a.hex_a6.Def_Carlson_TwoVariable_Quadratic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regRContinued_firstQuadratic (t β x y : ℂ) (hz : FirstQuadraticDomain x y) :
    regCarlsonRContinued (2 * t) (pair x y) hz.1 (pair β β) =
      quadraticGammaRatio β * regCarlsonRContinued t
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
        (pair (β + t) (1 / 2 - t)) := by sorry
