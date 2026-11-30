-- Prove2me | Theorems.hex_6c.hex_58.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_joint
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRSlit_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:03:09.310575+00:00
-- url     : https://prove2.me/theorems/6c58db45-2544-55c4-be18-954d5b70ebb2
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RSlit joint
-- statement:
--   The exponent is `none`, parameters are `some (inl i)`, and nodes are `some (inr i)`.
--   This is the full joint holomorphy assertion of Carlson's Theorem 6.8-2.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L128-L141
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L128-L141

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

theorem DirichletTransform.analyticOnNhd_regCarlsonRSlit_joint :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      regCarlsonRSlit (p none) (fun i => p (some (.inl i))) (fun i => p (some (.inr i))))
      {p | (fun i => p (some (.inr i))) ∈ carlsonRSlitDomain} := by sorry
