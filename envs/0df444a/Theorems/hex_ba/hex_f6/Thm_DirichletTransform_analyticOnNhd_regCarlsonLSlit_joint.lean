-- Prove2me | Theorems.hex_ba.hex_f6.Thm_DirichletTransform_analyticOnNhd_regCarlsonLSlit_joint
-- name    : DirichletTransform.analyticOnNhd_regCarlsonLSlit_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:14:58.406659+00:00
-- url     : https://prove2.me/theorems/baf6636c-56c2-592f-8408-91a4722c00a8
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson LSlit joint
-- statement:
--   Carlson (1987), (2.1): full joint holomorphy, with no parameter exceptions after
--   Gamma regularization. The coordinates are exponent, parameters, then nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L41-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L41-L55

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

theorem DirichletTransform.analyticOnNhd_regCarlsonLSlit_joint :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      regCarlsonLSlit (p none) (fun i => p (some (.inl i))) (fun i => p (some (.inr i))))
      {p | (fun i => p (some (.inr i))) ∈ carlsonRSlitDomain} := by sorry
