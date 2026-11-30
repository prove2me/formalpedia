-- Prove2me | Theorems.hex_c4.hex_70.Thm_DirichletTransform_regCarlsonRSlit_eq_circleIntegral
-- name    : DirichletTransform.regCarlsonRSlit_eq_circleIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:36.173063+00:00
-- url     : https://prove2.me/theorems/c470c9b6-a579-5ed9-b138-753a421c268e
-- title:
--   Dirichlet Transform: reg Carlson RSlit eq circle Integral
-- statement:
--   The circle form of the generalized Cauchy representation for `R_t`, at all
--   complex parameters. This is the power-kernel specialization of 6.3-4, not the
--   different beta-resolvent ellipse formula 6.8-7.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L70-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L70-L81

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

theorem DirichletTransform.regCarlsonRSlit_eq_circleIntegral (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hD : closedBall c R ⊆ slitPlane) (hz : Set.range z ⊆ ball c R) :
    regCarlsonRSlit t b z = (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ s in C(c, R), continuedRegCarlsonResolvent 0 b z s * s ^ t := by sorry
