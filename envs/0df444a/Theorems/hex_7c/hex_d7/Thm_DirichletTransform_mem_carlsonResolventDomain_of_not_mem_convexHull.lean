-- Prove2me | Theorems.hex_7c.hex_d7.Thm_DirichletTransform_mem_carlsonResolventDomain_of_not_mem_convexHull
-- name    : DirichletTransform.mem_carlsonResolventDomain_of_not_mem_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:43:14.961261+00:00
-- url     : https://prove2.me/theorems/7cd7cebe-99af-5b3e-863f-018c62414ef6
-- title:
--   Dirichlet Transform: mem carlson Resolvent Domain of not mem convex Hull
-- statement:
--   In particular, every point outside the convex hull is in the resolvent domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L48-L51
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L48-L51

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mem_carlsonResolventDomain_of_not_mem_convexHull
    {s : ℂ} {z : ι → ℂ} (hs : s ∉ convexHull ℝ (Set.range z)) :
    (s, z) ∈ carlsonResolventDomain := by sorry
