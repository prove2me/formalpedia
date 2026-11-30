-- Prove2me | Theorems.hex_55.hex_39.Thm_DirichletTransform_isJointRegCarlsonContinuationOn_regCarlsonRSlit
-- name    : DirichletTransform.isJointRegCarlsonContinuationOn_regCarlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:40:37.530125+00:00
-- url     : https://prove2.me/theorems/553976ba-704d-5398-aab8-62b73eb20d0a
-- title:
--   Dirichlet Transform: is Joint Reg Carlson Continuation On reg Carlson RSlit
-- statement:
--   The slit R-function satisfies the general-average characterization, with
--   native agreement wherever the full node convex hull lies in the slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L31-L46
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L31-L46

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

theorem DirichletTransform.isJointRegCarlsonContinuationOn_regCarlsonRSlit (t : ℂ) :
    IsJointRegCarlsonContinuationOn slitPlane (fun w => w ^ t)
      (fun p : (ι → ℂ) × (ι → ℂ) => regCarlsonRSlit t p.1 p.2) := by sorry
