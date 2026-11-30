-- Prove2me | Theorems.hex_d5.hex_ed.Thm_DirichletTransform_const_mem_carlsonIntegralNodeDomain
-- name    : DirichletTransform.const_mem_carlsonIntegralNodeDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:13:26.959763+00:00
-- url     : https://prove2.me/theorems/d5ed7a4a-d567-5dfb-9324-e5701e51f9e9
-- title:
--   Dirichlet Transform: const mem carlson Integral Node Domain
-- statement:
--   Constant node tuples belong whenever their common value belongs.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L61-L65
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L61-L65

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

theorem DirichletTransform.const_mem_carlsonIntegralNodeDomain {D : Set ℂ} {c : ℂ} (hc : c ∈ D) :
    (fun _ : ι => c) ∈ carlsonIntegralNodeDomain D := by sorry
