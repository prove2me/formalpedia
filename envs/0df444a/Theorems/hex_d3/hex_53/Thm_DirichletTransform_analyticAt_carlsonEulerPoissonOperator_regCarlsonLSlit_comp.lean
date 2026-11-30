-- Prove2me | Theorems.hex_d3.hex_53.Thm_DirichletTransform_analyticAt_carlsonEulerPoissonOperator_regCarlsonLSlit_comp
-- name    : DirichletTransform.analyticAt_carlsonEulerPoissonOperator_regCarlsonLSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:34.632588+00:00
-- url     : https://prove2.me/theorems/d353fc58-ba8b-597d-89e9-7d71d64a23fd
-- title:
--   Dirichlet Transform: analytic At carlson Euler Poisson Operator reg Carlson LSlit comp
-- statement:
--   The entire Euler–Poisson expression is jointly holomorphic in all its arguments.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/EulerPoisson.lean#L45-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/EulerPoisson.lean#L45-L66

module
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Definitions.hex_9c.hex_cd.Def_Carlson_L_EulerPoisson
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticAt_carlsonEulerPoissonOperator_regCarlsonLSlit_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) (i j : ι) :
    AnalyticAt ℂ (fun q => carlsonEulerPoissonOperator i j (b q) (z q)
      (regCarlsonLSlit (t q) (b q))) p := by sorry
