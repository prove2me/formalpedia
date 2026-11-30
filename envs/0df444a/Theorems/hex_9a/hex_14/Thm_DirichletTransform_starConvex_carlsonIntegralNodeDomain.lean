-- Prove2me | Theorems.hex_9a.hex_14.Thm_DirichletTransform_starConvex_carlsonIntegralNodeDomain
-- name    : DirichletTransform.starConvex_carlsonIntegralNodeDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:21:52.158942+00:00
-- url     : https://prove2.me/theorems/9a14f9ff-9d25-51c7-8f85-b3b1bde8df1f
-- title:
--   Dirichlet Transform: star Convex carlson Integral Node Domain
-- statement:
--   Star-convexity passes from the scalar domain to the admissible node tuples.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L68-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L68-L81

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.starConvex_carlsonIntegralNodeDomain {D : Set ℂ} {c : ℂ}
    (hD : StarConvex ℝ c D) :
    StarConvex ℝ (fun _ : ι => c) (carlsonIntegralNodeDomain D) := by sorry
