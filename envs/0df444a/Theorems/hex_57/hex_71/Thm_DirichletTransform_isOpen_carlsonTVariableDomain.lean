-- Prove2me | Theorems.hex_57.hex_71.Thm_DirichletTransform_isOpen_carlsonTVariableDomain
-- name    : DirichletTransform.isOpen_carlsonTVariableDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:06.472625+00:00
-- url     : https://prove2.me/theorems/5771e2f5-91f3-4f39-b1a9-0a76313660c1
-- title:
--   Dirichlet Transform: is Open carlson TVariable Domain
-- statement:
--   The intrinsic T-variable domain is open.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L173-L201
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L173-L201

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isOpen_carlsonTVariableDomain :
    IsOpen (carlsonTVariableDomain : Set (ι → ℂ)) := by sorry
