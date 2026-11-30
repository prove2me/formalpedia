-- Prove2me | Theorems.hex_a6.hex_c1.Thm_MeasureTheory_lintegral_posSimplex_scale
-- name    : MeasureTheory.lintegral_posSimplex_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:54:12.65214+00:00
-- url     : https://prove2.me/theorems/a6c112ee-d8d1-4583-a59e-fd25f3445f71
-- title:
--   Measure Theory: lintegral pos Simplex scale
-- statement:
--   Scaling a positive-simplex slice in the nonnegative integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L332-L375
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Slicing.lean#L332-L375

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

theorem MeasureTheory.lintegral_posSimplex_scale
    {α : Type*} [Fintype α] (i : α) (c : ℝ) (hc : 0 < c)
    (g : ({j : α // j ≠ i} → ℝ) → ENNReal) :
    ∫⁻ y in posSimplex {j : α // j ≠ i} c, g y =
      ENNReal.ofReal (c ^ (Fintype.card α - 1)) *
        ∫⁻ x in posSimplex {j : α // j ≠ i} 1, g (c • x) := by sorry
