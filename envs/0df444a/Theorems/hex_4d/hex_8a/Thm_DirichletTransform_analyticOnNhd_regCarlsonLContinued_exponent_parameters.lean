-- Prove2me | Theorems.hex_4d.hex_8a.Thm_DirichletTransform_analyticOnNhd_regCarlsonLContinued_exponent_parameters
-- name    : DirichletTransform.analyticOnNhd_regCarlsonLContinued_exponent_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:41.398687+00:00
-- url     : https://prove2.me/theorems/4d8af989-bc6f-5f0f-875d-782ca48283a1
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson LContinued exponent parameters
-- statement:
--   Joint entireness in the exponent and the Dirichlet parameters, including
--   nonpositive integral parameters and totals.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L48-L60
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L48-L60

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonLContinued_exponent_parameters {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonLContinued (p none) z hz (fun i => p (some i))) Set.univ := by sorry
