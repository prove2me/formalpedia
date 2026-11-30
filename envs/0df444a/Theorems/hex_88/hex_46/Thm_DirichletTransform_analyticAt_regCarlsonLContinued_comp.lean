-- Prove2me | Theorems.hex_88.hex_46.Thm_DirichletTransform_analyticAt_regCarlsonLContinued_comp
-- name    : DirichletTransform.analyticAt_regCarlsonLContinued_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:40.703338+00:00
-- url     : https://prove2.me/theorems/8846e06f-caf6-58f6-86a2-86431ebb2a32
-- title:
--   Dirichlet Transform: analytic At reg Carlson LContinued comp
-- statement:
--   Analytic substitutions in the exponent and parameters preserve analyticity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L63-L76
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L63-L76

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

theorem DirichletTransform.analyticAt_regCarlsonLContinued_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {b : E → ι → ℂ} {p : E} {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p) :
    AnalyticAt ℂ (fun w => regCarlsonLContinued (f w) z hz (b w)) p := by sorry
