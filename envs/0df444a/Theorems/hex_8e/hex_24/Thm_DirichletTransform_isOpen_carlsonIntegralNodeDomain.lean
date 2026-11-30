-- Prove2me | Theorems.hex_8e.hex_24.Thm_DirichletTransform_isOpen_carlsonIntegralNodeDomain
-- name    : DirichletTransform.isOpen_carlsonIntegralNodeDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:21:18.471168+00:00
-- url     : https://prove2.me/theorems/8e24c2bc-ccec-5272-8a94-8bbbf473df90
-- title:
--   Dirichlet Transform: is Open carlson Integral Node Domain
-- statement:
--   Compactness of the simplex gives openness without requiring convexity of `D`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L47-L58
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L47-L58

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

theorem DirichletTransform.isOpen_carlsonIntegralNodeDomain {D : Set ℂ} (hD : IsOpen D) :
    IsOpen (carlsonIntegralNodeDomain (ι := ι) D) := by sorry
