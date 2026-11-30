-- Prove2me | Theorems.hex_bd.hex_6d.Thm_Convexity_StdSimplex_measurableEmbedding_coordinates
-- name    : Convexity.StdSimplex.measurableEmbedding_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:40.508002+00:00
-- url     : https://prove2.me/theorems/bd6d2e63-1784-515c-ac85-c7af3acca3d9
-- title:
--   Std Simplex: measurable Embedding coordinates
-- statement:
--   The Std Simplex construction uses the measurable Embedding coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L144-L146
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean#L144-L146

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

theorem Convexity.StdSimplex.measurableEmbedding_coordinates :
    MeasurableEmbedding (coordinates (R := ℝ) (ι := ι)) := by sorry
