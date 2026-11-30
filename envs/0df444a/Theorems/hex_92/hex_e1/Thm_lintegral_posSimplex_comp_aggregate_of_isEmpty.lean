-- Prove2me | Theorems.hex_92.hex_e1.Thm_lintegral_posSimplex_comp_aggregate_of_isEmpty
-- name    : lintegral_posSimplex_comp_aggregate_of_isEmpty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:37.685667+00:00
-- url     : https://prove2.me/theorems/92e128b0-5096-4610-b195-5f7ff369053c
-- title:
--   lintegral pos Simplex comp aggregate of is Empty: lintegral pos Simplex comp aggregate of is Empty
-- statement:
--   The solid-simplex aggregation formula when the target index type is empty.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L243-L261
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L243-L261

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

theorem lintegral_posSimplex_comp_aggregate_of_isEmpty
    {α β : Type*} [Fintype α] [Fintype β] [IsEmpty β]
    (f : α → β) (_hf : Function.Surjective f) (r : ℝ) (hr : 0 ≤ r)
    (g : (β → ℝ) → ENNReal) (_hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (FunOnFinite.linearMap ℝ ℝ f x) =
      ∫⁻ z in posSimplex β r, g z * posSimplexAggregateDensity f z := by sorry
