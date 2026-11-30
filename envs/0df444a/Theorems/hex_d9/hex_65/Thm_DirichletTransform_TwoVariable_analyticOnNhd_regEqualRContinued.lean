-- Prove2me | Theorems.hex_d9.hex_65.Thm_DirichletTransform_TwoVariable_analyticOnNhd_regEqualRContinued
-- name    : DirichletTransform.TwoVariable.analyticOnNhd_regEqualRContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:24:34.071915+00:00
-- url     : https://prove2.me/theorems/d9655e35-c44f-54dc-b8d2-06d6769f9738
-- title:
--   Two Variable: analytic On Nhd reg Equal RContinued
-- statement:
--   The canonical equal-parameter regularization is entire in `β`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L151-L154
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L151-L154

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

theorem DirichletTransform.TwoVariable.analyticOnNhd_regEqualRContinued (t x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (regEqualRContinued t x y hz) univ := by sorry
