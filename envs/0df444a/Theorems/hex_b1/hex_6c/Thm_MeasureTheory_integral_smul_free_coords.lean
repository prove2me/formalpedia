-- Prove2me | Theorems.hex_b1.hex_6c.Thm_MeasureTheory_integral_smul_free_coords
-- name    : MeasureTheory.integral_smul_free_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T07:30:17.398735+00:00
-- url     : https://prove2.me/theorems/b16c9fe7-06ab-419e-9b65-b81d317a9e82
-- title:
--   Measure Theory: integral smul free coords
-- statement:
--   Scaling the free coordinates by `c` divides the Bochner integral by
--   `c ^ (card ι - 1)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L38-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Basic.lean#L38-L55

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

theorem MeasureTheory.integral_smul_free_coords
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ι) (c : ℝ) (hc : 0 < c)
    (f : ({j : ι // j ≠ i} → ℝ) → E) :
  ∫ x, f (c • x) ∂volume =
    (c ^ (card ι - 1))⁻¹ • ∫ x, f x ∂volume := by sorry
