-- Prove2me | Theorems.hex_ae.hex_84.Thm_DirichletTransform_TwoVariable_analyticOnNhd_regEqualLContinued_joint
-- name    : DirichletTransform.TwoVariable.analyticOnNhd_regEqualLContinued_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:30.692631+00:00
-- url     : https://prove2.me/theorems/ae843da0-06e6-5775-bf80-7244656b0be5
-- title:
--   Two Variable: analytic On Nhd reg Equal LContinued joint
-- statement:
--   Entire dependence on both the exponent and the equal Dirichlet parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L41-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L41-L54

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.analyticOnNhd_regEqualLContinued_joint (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun p : Fin 2 → ℂ => regEqualLContinued (p 0) x y hz (p 1)) univ := by sorry
