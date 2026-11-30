-- Prove2me | Theorems.hex_4c.hex_38.Thm_DirichletTransform_regCarlsonRSlit_eq_integral_of_convexHull
-- name    : DirichletTransform.regCarlsonRSlit_eq_integral_of_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:31.517126+00:00
-- url     : https://prove2.me/theorems/4c3886e2-29ba-5bb8-8bbc-c0fcdf842611
-- title:
--   Dirichlet Transform: reg Carlson RSlit eq integral of convex Hull
-- statement:
--   Principal-branch native agreement on the full admissible convex-hull domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L56-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L56-L59

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRSlit_eq_integral_of_convexHull (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regCarlsonRSlit t b z = regCarlsonRIntegral t b z := by sorry
