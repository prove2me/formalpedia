-- Prove2me | Theorems.hex_be.hex_bf.Thm_DirichletTransform_isOpen_carlsonNodeDomain
-- name    : DirichletTransform.isOpen_carlsonNodeDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:01.498262+00:00
-- url     : https://prove2.me/theorems/bebff6da-2b30-58dd-b267-ddbdfa7da912
-- title:
--   Dirichlet Transform: is Open carlson Node Domain
-- statement:
--   A finite tuple of points in an open scalar domain varies in an open set.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L42-L45
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L42-L45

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

theorem DirichletTransform.isOpen_carlsonNodeDomain {D : Set ℂ} (hD : IsOpen D) :
    IsOpen {z : ι → ℂ | Set.range z ⊆ D} := by sorry
