-- Prove2me | Theorems.hex_b1.hex_1a.Thm_DirichletTransform_exists_isJointRegCarlsonContinuationOn_of_convex
-- name    : DirichletTransform.exists_isJointRegCarlsonContinuationOn_of_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:45:37.060356+00:00
-- url     : https://prove2.me/theorems/b11a18ab-4070-4cb2-9260-3385652b4fa2
-- title:
--   Dirichlet Transform: exists is Joint Reg Carlson Continuation On of convex
-- statement:
--   The established convex-domain theorem supplies the domain-aware predicate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L109-L114
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L109-L114

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_isJointRegCarlsonContinuationOn_of_convex
    {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ, IsJointRegCarlsonContinuationOn D f G := by sorry
