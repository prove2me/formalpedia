-- Prove2me | Theorems.hex_a9.hex_74.Thm_MeasureTheory_volume_preserving_funSplitAt
-- name    : MeasureTheory.volume_preserving_funSplitAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:54:09.692324+00:00
-- url     : https://prove2.me/theorems/a974dbab-a13e-4f5d-bb15-4fdf72176b6e
-- title:
--   Measure Theory: volume preserving fun Split At
-- statement:
--   Splitting one coordinate from a finite real coordinate space preserves product Lebesgue
--   measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L39-L73
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L39-L73

module
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical

theorem MeasureTheory.volume_preserving_funSplitAt (i : ι) :
    MeasurePreserving (Homeomorph.funSplitAt ℝ i) volume (volume.prod volume) := by sorry
