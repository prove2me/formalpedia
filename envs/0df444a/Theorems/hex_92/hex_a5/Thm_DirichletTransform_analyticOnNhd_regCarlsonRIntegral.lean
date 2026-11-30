-- Prove2me | Theorems.hex_92.hex_a5.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:21:54.420725+00:00
-- url     : https://prove2.me/theorems/92a53ccb-a4fa-4ff8-ae23-2af9cffc94ab
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RIntegral
-- statement:
--   Carlson's joint analyticity assertion in Theorem 5.9-2, restricted to the nodes, for the
--   native regularized integral on the right-half-plane variable domain.
--
--   The coordinate differentiation theorem above supplies the derivatives. The
--   analytic-under-the-integral argument is stated jointly because this is the form needed for
--   the identity principle and for the differential equations.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L134-L148
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L134-L148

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

theorem DirichletTransform.analyticOnNhd_regCarlsonRIntegral (t : ℂ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    AnalyticOnNhd ℂ (regCarlsonRIntegral t b) carlsonRVariableDomain := by sorry
