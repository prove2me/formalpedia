-- Prove2me | Theorems.hex_6b.hex_ae.Thm_DirichletTransform_analyticAt_regCarlsonLSlit_comp
-- name    : DirichletTransform.analyticAt_regCarlsonLSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:57:30.025025+00:00
-- url     : https://prove2.me/theorems/6bae6255-a0ae-502d-9b5f-80d5b9115f19
-- title:
--   Dirichlet Transform: analytic At reg Carlson LSlit comp
-- statement:
--   Analytic substitutions in all arguments preserve analyticity on the slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L58-L74
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L58-L74

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticAt_regCarlsonLSlit_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) :
    AnalyticAt ℂ (fun q => regCarlsonLSlit (t q) (b q) (z q)) p := by sorry
