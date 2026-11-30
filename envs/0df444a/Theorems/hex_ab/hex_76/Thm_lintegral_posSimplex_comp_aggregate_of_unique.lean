-- Prove2me | Theorems.hex_ab.hex_76.Thm_lintegral_posSimplex_comp_aggregate_of_unique
-- name    : lintegral_posSimplex_comp_aggregate_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:44.06249+00:00
-- url     : https://prove2.me/theorems/ab7609ad-9c52-4356-8912-f6bf8f4a6245
-- title:
--   lintegral pos Simplex comp aggregate of unique: lintegral pos Simplex comp aggregate of unique
-- statement:
--   The solid-simplex aggregation formula when the target has a unique coordinate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L264-L332
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L264-L332

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem lintegral_posSimplex_comp_aggregate_of_unique
    {α β : Type*} [Fintype α] [Fintype β] [Unique β]
    (f : α → β) (hf : Function.Surjective f) (r : ℝ) (hr : 0 ≤ r)
    (g : (β → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (FunOnFinite.linearMap ℝ ℝ f x) =
      ∫⁻ z in posSimplex β r, g z * posSimplexAggregateDensity f z := by sorry
