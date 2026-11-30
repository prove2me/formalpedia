-- Prove2me | Theorems.hex_b4.hex_c5.Thm_DirichletTransform_mem_carlsonIntegralNodeDomain_iff
-- name    : DirichletTransform.mem_carlsonIntegralNodeDomain_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:37.854197+00:00
-- url     : https://prove2.me/theorems/b4c5d1f4-4d3d-44c7-95e4-6f31f42a8464
-- title:
--   Dirichlet Transform: mem carlson Integral Node Domain iff
-- statement:
--   Convex-hull containment can be tested on the simplex coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L31-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L31-L38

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

theorem DirichletTransform.mem_carlsonIntegralNodeDomain_iff {D : Set ℂ} {z : ι → ℂ} :
    z ∈ carlsonIntegralNodeDomain D ↔
      ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι, carlsonAffineForm z u ∈ D := by sorry
