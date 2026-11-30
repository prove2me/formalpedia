-- Prove2me | Theorems.hex_b3.hex_b0.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_congr_fun
-- name    : DirichletTransform.IsJointRegCarlsonContinuationOn.congr_fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:49.43717+00:00
-- url     : https://prove2.me/theorems/b3b0d24f-7178-565a-87b4-4636caf15e9e
-- title:
--   Is Joint Reg Carlson Continuation On: congr fun
-- statement:
--   Changing the scalar function outside its holomorphy domain does not change
--   the continuation predicate. In particular, a total Lean function does not impose
--   spurious native-integral conditions outside `D`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L68-L77
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L68-L77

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

theorem DirichletTransform.IsJointRegCarlsonContinuationOn.congr_fun
    {D : Set ℂ} {f g : ℂ → ℂ} {G : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : IsJointRegCarlsonContinuationOn D f G) (hfg : Set.EqOn f g D) :
    IsJointRegCarlsonContinuationOn D g G := by sorry
