-- Prove2me | Theorems.hex_a1.hex_b0.Thm_DirichletTransform_isConnected_carlsonIntegralNodeDomain
-- name    : DirichletTransform.isConnected_carlsonIntegralNodeDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:22:00.070141+00:00
-- url     : https://prove2.me/theorems/a1b022b6-78e9-5ff8-bcce-ba38cf50d769
-- title:
--   Dirichlet Transform: is Connected carlson Integral Node Domain
-- statement:
--   The admissible node domain is connected for a nonempty star-convex scalar domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L84-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L84-L88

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

theorem DirichletTransform.isConnected_carlsonIntegralNodeDomain {D : Set ℂ} {c : ℂ}
    (hD : StarConvex ℝ c D) (hc : c ∈ D) :
    IsConnected (carlsonIntegralNodeDomain (ι := ι) D) := by sorry
