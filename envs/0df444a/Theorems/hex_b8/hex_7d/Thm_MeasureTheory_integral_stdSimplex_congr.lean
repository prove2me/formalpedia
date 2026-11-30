-- Prove2me | Theorems.hex_b8.hex_7d.Thm_MeasureTheory_integral_stdSimplex_congr
-- name    : MeasureTheory.integral_stdSimplex_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:47:50.896156+00:00
-- url     : https://prove2.me/theorems/b87dd653-5c24-5df6-b697-42f8d53eead0
-- title:
--   Measure Theory: integral std Simplex congr
-- statement:
--   The integral of `f` over the standard simplex depends only on the values of `f` on
--   the standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L112-L123
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L112-L123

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

theorem MeasureTheory.integral_stdSimplex_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (ι → ℝ) → E}
    (hfg : Set.EqOn f g (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, f u ∂stdSimplexMeasure =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, g u ∂stdSimplexMeasure := by sorry
