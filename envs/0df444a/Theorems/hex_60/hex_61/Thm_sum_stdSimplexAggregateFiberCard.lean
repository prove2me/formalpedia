-- Prove2me | Theorems.hex_60.hex_61.Thm_sum_stdSimplexAggregateFiberCard
-- name    : sum_stdSimplexAggregateFiberCard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:22.130256+00:00
-- url     : https://prove2.me/theorems/60617a04-9d39-47f1-92fd-5d9afcde67c2
-- title:
--   sum std Simplex Aggregate Fiber Card: sum std Simplex Aggregate Fiber Card
-- statement:
--   The cardinalities of all fibers of a map from a finite type sum to the cardinality of its
--   domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L103-L112
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L103-L112

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity

theorem sum_stdSimplexAggregateFiberCard {κ : Type*} [Fintype κ] (f : ι → κ) :
    ∑ k, stdSimplexAggregateFiberCard f k = Fintype.card ι := by sorry
