-- Prove2me | Theorems.hex_ce.hex_6b.Thm_DirichletTransform_carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain
-- name    : DirichletTransform.carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:20.727393+00:00
-- url     : https://prove2.me/theorems/ce6b1cef-f8c7-5432-89b4-b65401fcb7ff
-- title:
--   Dirichlet Transform: carlson Affine Form ne zero of mem carlson TVariable Domain
-- statement:
--   On the T-variable domain, Carlson's affine form never vanishes on the standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L57-L64
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L57-L64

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

theorem DirichletTransform.carlsonAffineForm_ne_zero_of_mem_carlsonTVariableDomain
    {z : ι → ℂ} (hz : z ∈ carlsonTVariableDomain)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ≠ 0 := by sorry
