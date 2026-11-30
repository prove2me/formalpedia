-- Prove2me | Theorems.hex_9a.hex_55.Thm_DirichletTransform_analyticAt_carlsonPartialDeriv_regCarlsonRSlit_comp
-- name    : DirichletTransform.analyticAt_carlsonPartialDeriv_regCarlsonRSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:51.574693+00:00
-- url     : https://prove2.me/theorems/9a55f432-df3a-54db-9ccf-d6a9776ddf9d
-- title:
--   Dirichlet Transform: analytic At carlson Partial Deriv reg Carlson RSlit comp
-- statement:
--   The Dirichlet Transform construction uses the analytic At carlson Partial Deriv reg Carlson RSlit comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L48-L64
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L48-L64

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticAt_carlsonPartialDeriv_regCarlsonRSlit_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) (i : ι) :
    AnalyticAt ℂ (fun q => carlsonPartialDeriv i (regCarlsonRSlit (t q) (b q)) (z q)) p := by sorry
