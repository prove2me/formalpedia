-- Prove2me | Theorems.hex_5b.hex_33.Thm_stdSimplexAggregate_one
-- name    : stdSimplexAggregate_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:04.133229+00:00
-- url     : https://prove2.me/theorems/5b330fe5-34e5-5ffb-bdb3-731e35ad3ba3
-- title:
--   std Simplex Aggregate one: std Simplex Aggregate one
-- statement:
--   Aggregating the constant-one vector records the cardinality of each fiber.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L115-L122
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Aggregation.lean#L115-L122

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

theorem stdSimplexAggregate_one {κ S : Type*} [Finite κ] [Semiring S]
    (f : ι → κ) (k : κ) :
    stdSimplexAggregate f (fun _ => (1 : S)) k =
      (stdSimplexAggregateFiberCard f k : S) := by sorry
