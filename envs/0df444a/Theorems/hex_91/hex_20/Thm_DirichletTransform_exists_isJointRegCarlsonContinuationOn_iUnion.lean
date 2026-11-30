-- Prove2me | Theorems.hex_91.hex_20.Thm_DirichletTransform_exists_isJointRegCarlsonContinuationOn_iUnion
-- name    : DirichletTransform.exists_isJointRegCarlsonContinuationOn_iUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:43:55.173402+00:00
-- url     : https://prove2.me/theorems/9120b231-da41-51a2-bb3d-4b6d2a2c1a90
-- title:
--   Dirichlet Transform: exists is Joint Reg Carlson Continuation On i Union
-- statement:
--   Local joint continuations on increasing connected open scalar domains glue
--   to a joint continuation on their union. Compactness handles both the node set
--   and, for native agreement, its entire convex hull. No nonempty-index assumption
--   is needed. This theorem does not construct the local continuations or the cover.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L120-L156
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L120-L156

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

theorem DirichletTransform.exists_isJointRegCarlsonContinuationOn_iUnion
    (U : ℕ → Set ℂ) (hUo : ∀ n, IsOpen (U n))
    (hUc : ∀ n, IsConnected (U n)) (hUm : Monotone U)
    {f : ℂ → ℂ}
    (hF : ∀ n, ∃ F : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      IsJointRegCarlsonContinuationOn (U n) f F) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      IsJointRegCarlsonContinuationOn (⋃ n, U n) f G := by sorry
