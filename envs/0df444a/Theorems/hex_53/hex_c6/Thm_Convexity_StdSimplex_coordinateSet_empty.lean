-- Prove2me | Theorems.hex_53.hex_c6.Thm_Convexity_StdSimplex_coordinateSet_empty
-- name    : Convexity.StdSimplex.coordinateSet_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:47.13466+00:00
-- url     : https://prove2.me/theorems/53c656bc-87b2-5aab-b42b-a15dcb8d3950
-- title:
--   Std Simplex: coordinate Set empty
-- statement:
--   The Std Simplex construction uses the coordinate Set empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L85-L87
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L85-L87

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

theorem Convexity.StdSimplex.coordinateSet_empty [Nontrivial R] [IsEmpty ι] : coordinateSet R ι = ∅ := by sorry
