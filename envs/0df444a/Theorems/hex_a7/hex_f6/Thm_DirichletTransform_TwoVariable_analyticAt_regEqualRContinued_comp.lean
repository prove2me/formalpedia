-- Prove2me | Theorems.hex_a7.hex_f6.Thm_DirichletTransform_TwoVariable_analyticAt_regEqualRContinued_comp
-- name    : DirichletTransform.TwoVariable.analyticAt_regEqualRContinued_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:33:46.658082+00:00
-- url     : https://prove2.me/theorems/a7f615e4-6227-50b8-b6b5-0dac6e750c30
-- title:
--   Two Variable: analytic At reg Equal RContinued comp
-- statement:
--   Joint analytic dependence on the exponent and the equal Dirichlet parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L186-L200
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L186-L200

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

theorem DirichletTransform.TwoVariable.analyticAt_regEqualRContinued_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f b : E → ℂ} {p : E} {x y : ℂ} (hz : pair x y ∈ carlsonRVariableDomain)
    (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p) :
    AnalyticAt ℂ (fun w => regEqualRContinued (f w) x y hz (b w)) p := by sorry
