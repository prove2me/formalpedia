-- Prove2me | Theorems.hex_82.hex_ea.Thm_DirichletTransform_TwoVariable_Gamma_mul_quadraticGammaRatio
-- name    : DirichletTransform.TwoVariable.Gamma_mul_quadraticGammaRatio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:43.639499+00:00
-- url     : https://prove2.me/theorems/82eafb72-9ba2-5ec6-b27e-43cdcb7dc8fa
-- title:
--   Two Variable: Gamma mul quadratic Gamma Ratio
-- statement:
--   Duplication converts the native normalization into the equal-parameter normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L37-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L37-L47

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

theorem DirichletTransform.TwoVariable.Gamma_mul_quadraticGammaRatio {β : ℂ} (hβ : 0 < β.re) :
    Gamma (β + β) * quadraticGammaRatio β = Gamma (β + 1 / 2) := by sorry
