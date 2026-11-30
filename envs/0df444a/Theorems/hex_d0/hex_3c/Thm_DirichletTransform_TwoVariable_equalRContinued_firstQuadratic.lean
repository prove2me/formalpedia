-- Prove2me | Theorems.hex_d0.hex_3c.Thm_DirichletTransform_TwoVariable_equalRContinued_firstQuadratic
-- name    : DirichletTransform.TwoVariable.equalRContinued_firstQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:00:24.276074+00:00
-- url     : https://prove2.me/theorems/d03cdd32-71cd-507e-8026-8c35c8758cca
-- title:
--   Two Variable: equal RContinued first Quadratic
-- statement:
--   Carlson 6.9-3 on the full common parameter domain of the ordinary functions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L255-L260
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L255-L260

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.equalRContinued_firstQuadratic (t β x y : ℂ) (hz : FirstQuadraticDomain x y)
    (_hβ : IsCarlsonGammaRegular (β + 1 / 2)) :
    equalRContinued (2 * t) x y hz.1 β = Gamma (β + 1 / 2) * regCarlsonRContinued t
      (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) hz.2
      (pair (β + t) (1 / 2 - t)) := by sorry
