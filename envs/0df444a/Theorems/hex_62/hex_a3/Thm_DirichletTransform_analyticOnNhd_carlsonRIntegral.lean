-- Prove2me | Theorems.hex_62.hex_a3.Thm_DirichletTransform_analyticOnNhd_carlsonRIntegral
-- name    : DirichletTransform.analyticOnNhd_carlsonRIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:54.524653+00:00
-- url     : https://prove2.me/theorems/62a30d48-2e9e-5d50-bbb3-1921ad6611ff
-- title:
--   Dirichlet Transform: analytic On Nhd carlson RIntegral
-- statement:
--   The native unregularized R-integral is jointly analytic on the same variable domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L151-L155
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L151-L155

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonRIntegral (t : ℂ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (carlsonRIntegral t b) carlsonRVariableDomain := by sorry
