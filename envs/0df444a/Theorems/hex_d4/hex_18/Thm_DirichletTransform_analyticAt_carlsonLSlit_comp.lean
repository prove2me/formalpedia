-- Prove2me | Theorems.hex_d4.hex_18.Thm_DirichletTransform_analyticAt_carlsonLSlit_comp
-- name    : DirichletTransform.analyticAt_carlsonLSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:28:14.723377+00:00
-- url     : https://prove2.me/theorems/d418c7ab-e7e6-4717-9583-4dac6dbf3d02
-- title:
--   Dirichlet Transform: analytic At carlson LSlit comp
-- statement:
--   The Dirichlet Transform construction uses the analytic At carlson LSlit comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L90-L103
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L90-L103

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

theorem DirichletTransform.analyticAt_carlsonLSlit_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) (hc : ∀ n : ℕ, (∑ i, b p i) ≠ -n) :
    AnalyticAt ℂ (fun q => carlsonLSlit (t q) (b q) (z q)) p := by sorry
