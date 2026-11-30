-- Prove2me | Theorems.hex_95.hex_06.Thm_DirichletTransform_analyticOnNhd_regCarlsonRContinued_exponent_parameters
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRContinued_exponent_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:25:40.848052+00:00
-- url     : https://prove2.me/theorems/9506fa94-554f-406a-852a-f605cee74d5f
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RContinued exponent parameters
-- statement:
--   Joint entireness of the regularized continuation in the exponent and all parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointParameter.lean#L196-L204
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointParameter.lean#L196-L204

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonRContinued_exponent_parameters {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonRContinued (p none) z hz (fun i => p (some i))) Set.univ := by sorry
