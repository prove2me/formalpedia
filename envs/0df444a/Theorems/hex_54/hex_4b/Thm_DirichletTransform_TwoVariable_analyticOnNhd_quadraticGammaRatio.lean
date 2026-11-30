-- Prove2me | Theorems.hex_54.hex_4b.Thm_DirichletTransform_TwoVariable_analyticOnNhd_quadraticGammaRatio
-- name    : DirichletTransform.TwoVariable.analyticOnNhd_quadraticGammaRatio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:14:04.584466+00:00
-- url     : https://prove2.me/theorems/544bf890-4a75-5590-8eea-e0c1d166c4f3
-- title:
--   Two Variable: analytic On Nhd quadratic Gamma Ratio
-- statement:
--   Legendre's duplication ratio is entire.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L28-L34
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean#L28-L34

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

theorem DirichletTransform.TwoVariable.analyticOnNhd_quadraticGammaRatio : AnalyticOnNhd ℂ quadraticGammaRatio univ := by sorry
