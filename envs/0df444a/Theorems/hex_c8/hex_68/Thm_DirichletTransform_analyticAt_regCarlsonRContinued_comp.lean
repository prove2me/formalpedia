-- Prove2me | Theorems.hex_c8.hex_68.Thm_DirichletTransform_analyticAt_regCarlsonRContinued_comp
-- name    : DirichletTransform.analyticAt_regCarlsonRContinued_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:29:22.591389+00:00
-- url     : https://prove2.me/theorems/c8683edf-4876-5743-89c2-0a68972a58d0
-- title:
--   Dirichlet Transform: analytic At reg Carlson RContinued comp
-- statement:
--   The continued R-function remains analytic when the exponent and all parameters vary
--   analytically together. Parameter raising removes every native convergence restriction.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointParameter.lean#L136-L193
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointParameter.lean#L136-L193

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

theorem DirichletTransform.analyticAt_regCarlsonRContinued_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {b : E → ι → ℂ} {p : E} {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hf : AnalyticAt ℂ f p) (hb : AnalyticAt ℂ b p) :
    AnalyticAt ℂ (fun w => regCarlsonRContinued (f w) z hz (b w)) p := by sorry
