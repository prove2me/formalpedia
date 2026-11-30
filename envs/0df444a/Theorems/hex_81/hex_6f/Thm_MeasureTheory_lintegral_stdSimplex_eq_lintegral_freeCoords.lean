-- Prove2me | Theorems.hex_81.hex_6f.Thm_MeasureTheory_lintegral_stdSimplex_eq_lintegral_freeCoords
-- name    : MeasureTheory.lintegral_stdSimplex_eq_lintegral_freeCoords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:08:40.685288+00:00
-- url     : https://prove2.me/theorems/816f595c-9caa-4725-b39f-965a7229e6c7
-- title:
--   Measure Theory: lintegral std Simplex eq lintegral free Coords
-- statement:
--   A nonnegative integral over the standard simplex can be computed in any free-coordinate
--   chart.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L71-L76
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L71-L76

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_8b.hex_9a.Def_StdSimplexMeasure_Integral_Basic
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

theorem MeasureTheory.lintegral_stdSimplex_eq_lintegral_freeCoords
    [Nonempty ι] (i : ι) (f : (ι → ℝ) → ENNReal) :
    ∫⁻ u in Convexity.StdSimplex.coordinateSet ℝ ι, f u ∂stdSimplexMeasure =
      ∫⁻ x in stdSimplexFreeCoords i, f (stdSimplexCoordMap i x) := by sorry
