-- Prove2me | Theorems.hex_bd.hex_fa.Thm_DirichletTransform_sum_aggregate_dirichletParameters
-- name    : DirichletTransform.sum_aggregate_dirichletParameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:22:05.945936+00:00
-- url     : https://prove2.me/theorems/bdfa64ff-4627-548c-9f00-dbb077d28591
-- title:
--   Dirichlet Transform: sum aggregate dirichlet Parameters
-- statement:
--   Fiber summation preserves the total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Aggregation.lean#L24-L27
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Aggregation.lean#L24-L27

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

theorem DirichletTransform.sum_aggregate_dirichletParameters (q : ι → κ) (b : ι → ℂ) :
    ∑ k, stdSimplexAggregate q b k = ∑ i, b i := by sorry
