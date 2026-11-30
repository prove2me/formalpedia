-- Prove2me | Theorems.hex_a5.hex_b6.Thm_DirichletTransform_TwoVariable_analyticAt_regEqualLContinued_comp
-- name    : DirichletTransform.TwoVariable.analyticAt_regEqualLContinued_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:11.741443+00:00
-- url     : https://prove2.me/theorems/a5b636dc-6a39-50ad-8866-1cc994da7ae0
-- title:
--   Two Variable: analytic At reg Equal LContinued comp
-- statement:
--   Analytic substitutions in the exponent and equal parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L57-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L57-L67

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

theorem DirichletTransform.TwoVariable.analyticAt_regEqualLContinued_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f b : E → ℂ} {p : E} {x y : ℂ} (hz : pair x y ∈ carlsonRVariableDomain)
    (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p) :
    AnalyticAt ℂ (fun w => regEqualLContinued (f w) x y hz (b w)) p := by sorry
