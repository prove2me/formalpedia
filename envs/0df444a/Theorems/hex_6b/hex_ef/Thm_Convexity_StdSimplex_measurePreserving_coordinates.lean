-- Prove2me | Theorems.hex_6b.hex_ef.Thm_Convexity_StdSimplex_measurePreserving_coordinates
-- name    : Convexity.StdSimplex.measurePreserving_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:43:06.112189+00:00
-- url     : https://prove2.me/theorems/6bef70fd-0d1d-5821-b74c-98bc1b01fbc9
-- title:
--   Std Simplex: measure Preserving coordinates
-- statement:
--   The Std Simplex construction uses the measure Preserving coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L41-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean#L41-L44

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

theorem Convexity.StdSimplex.measurePreserving_coordinates :
    MeasurePreserving coordinates (coordinateMeasure (ι := ι))
      (stdSimplexMeasure.restrict (coordinateSet ℝ ι)) := by sorry
