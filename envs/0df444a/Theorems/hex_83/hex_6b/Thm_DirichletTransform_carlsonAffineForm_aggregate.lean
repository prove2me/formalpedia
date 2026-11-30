-- Prove2me | Theorems.hex_83.hex_6b.Thm_DirichletTransform_carlsonAffineForm_aggregate
-- name    : DirichletTransform.carlsonAffineForm_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:26:02.507927+00:00
-- url     : https://prove2.me/theorems/836b52c0-2048-53d8-87d0-4bd44e02d8d3
-- title:
--   Dirichlet Transform: carlson Affine Form aggregate
-- statement:
--   The affine form factors through aggregation when nodes are constant on blocks.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Aggregation.lean#L30-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Aggregation.lean#L30-L43

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_0e.hex_a7.Def_Dirichlet_Moments
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.carlsonAffineForm_aggregate (q : ι → κ) (z : κ → ℂ) (u : ι → ℝ) :
    carlsonAffineForm z (stdSimplexAggregate q u) = carlsonAffineForm (z ∘ q) u := by sorry
