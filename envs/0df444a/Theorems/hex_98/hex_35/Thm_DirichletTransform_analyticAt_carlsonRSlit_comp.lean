-- Prove2me | Theorems.hex_98.hex_35.Thm_DirichletTransform_analyticAt_carlsonRSlit_comp
-- name    : DirichletTransform.analyticAt_carlsonRSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:40:20.435118+00:00
-- url     : https://prove2.me/theorems/9835c4cb-2494-5eb3-aee5-10b74316ce38
-- title:
--   Dirichlet Transform: analytic At carlson RSlit comp
-- statement:
--   The ordinary, unregularized function is jointly analytic wherever the total parameter
--   avoids the Gamma poles. The regularized theorem above has no such exclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L179-L192
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L179-L192

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticAt_carlsonRSlit_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) (hc : ∀ n : ℕ, (∑ i, b p i) ≠ -n) :
    AnalyticAt ℂ (fun q => carlsonRSlit (t q) (b q) (z q)) p := by sorry
