-- Prove2me | Theorems.hex_a3.hex_5e.Thm_Convexity_StdSimplex_range_coordinates
-- name    : Convexity.StdSimplex.range_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:15.621425+00:00
-- url     : https://prove2.me/theorems/a35e38f4-155f-467d-b8fe-44c1d9fbaf16
-- title:
--   Std Simplex: range coordinates
-- statement:
--   The Std Simplex construction uses the range coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L68-L72
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L68-L72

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

theorem Convexity.StdSimplex.range_coordinates :
    Set.range (coordinates (R := R) (ι := ι)) = coordinateSet R ι := by sorry
