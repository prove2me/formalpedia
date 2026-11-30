-- Prove2me | Theorems.hex_84.hex_59.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_isRegCarlsonContinuation
-- name    : DirichletTransform.IsJointRegCarlsonContinuationOn.isRegCarlsonContinuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:12.229697+00:00
-- url     : https://prove2.me/theorems/84598b8d-4021-43ed-870f-305673a4950e
-- title:
--   Is Joint Reg Carlson Continuation On: is Reg Carlson Continuation
-- statement:
--   Native-compatible node tuples recover the previous fixed-node predicate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L48-L56
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L48-L56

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

theorem DirichletTransform.IsJointRegCarlsonContinuationOn.isRegCarlsonContinuation
    {D : Set ℂ} {f : ℂ → ℂ} {G : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : IsJointRegCarlsonContinuationOn D f G) {z : ι → ℂ}
    (hz : convexHull ℝ (Set.range z) ⊆ D) :
    IsRegCarlsonContinuation f z (fun b => G (b, z)) := by sorry
