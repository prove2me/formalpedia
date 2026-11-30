-- Prove2me | Theorems.hex_64.hex_9d.Thm_Convexity_StdSimplex_coordinateMeasure_apply
-- name    : Convexity.StdSimplex.coordinateMeasure_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:43:21.182794+00:00
-- url     : https://prove2.me/theorems/649d364e-7fe6-4ed9-ba04-a3cb4e9ea633
-- title:
--   Std Simplex: coordinate Measure apply
-- statement:
--   The Std Simplex construction uses the coordinate Measure apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L46-L48
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L46-L48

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

theorem Convexity.StdSimplex.coordinateMeasure_apply (s : Set (StdSimplex ℝ ι)) :
    coordinateMeasure s = stdSimplexMeasure (coordinates '' s) := by sorry
