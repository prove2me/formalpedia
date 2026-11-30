-- Prove2me | Theorems.hex_8c.hex_1d.Thm_MeasureTheory_integral_posSimplex_inner_slice
-- name    : MeasureTheory.integral_posSimplex_inner_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:16:29.860112+00:00
-- url     : https://prove2.me/theorems/8c1dac87-5672-4b34-a572-50ade8b2401c
-- title:
--   Measure Theory: integral pos Simplex inner slice
-- statement:
--   Evaluates the inner sliced integral by reindexing the double-complement and scaling.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L431-L478
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L431-L478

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

theorem MeasureTheory.integral_posSimplex_inner_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : ι) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) (f : (ι → ℝ) → E) :
    let C := {q : {q : ι // q ≠ j} // q ≠ ⟨i, hij⟩}
    ∫ y in posSimplex C (1 - t),
      f (stdSimplexCoordMap j ((Homeomorph.funSplitAt ℝ ⟨i, hij⟩).symm (t, y))) =
    ((1 - t) ^ (Fintype.card ι - 2)) •
      ∫ v in Convexity.StdSimplex.coordinateSet ℝ {q : ι // q ≠ i},
        f (stdSimplexCoordMap i (fun q ↦ (1 - t) * v q)) ∂stdSimplexMeasure := by sorry
