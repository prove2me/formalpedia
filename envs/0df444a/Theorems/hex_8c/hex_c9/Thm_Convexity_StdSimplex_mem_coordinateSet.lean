-- Prove2me | Theorems.hex_8c.hex_c9.Thm_Convexity_StdSimplex_mem_coordinateSet
-- name    : Convexity.StdSimplex.mem_coordinateSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:43.903986+00:00
-- url     : https://prove2.me/theorems/8cc92c4c-2b27-59ef-bb4f-c194b1c4c314
-- title:
--   Std Simplex: mem coordinate Set
-- statement:
--   The Std Simplex construction uses the mem coordinate Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L41-L42
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L41-L42

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Classical
open Convexity Convexity.StdSimplex
variable {R : Type*} [Semiring R] [PartialOrder R]
variable {ι : Type*} [Fintype ι]

theorem Convexity.StdSimplex.mem_coordinateSet {u : ι → R} :
    u ∈ coordinateSet R ι ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 := by sorry
