-- Prove2me | Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
-- name    : Convexity.StdSimplex.coordinateMeasure_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:54:09.298602+00:00
-- url     : https://prove2.me/theorems/cabe9b93-3c99-49d2-b147-c6aab984a72a
-- title:
--   Std Simplex: coordinate Measure univ
-- statement:
--   The Std Simplex construction uses the coordinate Measure univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L56-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L56-L59

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]

theorem Convexity.StdSimplex.coordinateMeasure_univ [Nonempty ι] :
    coordinateMeasure (Set.univ : Set (StdSimplex ℝ ι)) =
      1 / (Nat.factorial (Fintype.card ι - 1) : ENNReal) := by sorry
