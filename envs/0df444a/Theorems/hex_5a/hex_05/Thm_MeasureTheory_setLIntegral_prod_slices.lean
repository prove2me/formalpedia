-- Prove2me | Theorems.hex_5a.hex_05.Thm_MeasureTheory_setLIntegral_prod_slices
-- name    : MeasureTheory.setLIntegral_prod_slices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:21:34.365627+00:00
-- url     : https://prove2.me/theorems/5a05d269-7bbe-53b7-a936-93f1ec460cff
-- title:
--   Measure Theory: set LIntegral prod slices
-- statement:
--   Tonelli's theorem for a nonnegative integral restricted to a measurable subset `T` of a
--   product. The inner integral is over the section `{y | (x, y) ∈ T}`. Unlike
--   `setIntegral_prod_slices`, this result requires no integrability hypothesis.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L60-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L60-L71

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
set_option autoImplicit true
@[expose] public section
open MeasureTheory Set
public section
noncomputable section
open MeasureTheory

theorem MeasureTheory.setLIntegral_prod_slices
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (T : Set (α × β)) (hT : MeasurableSet T)
    (f : α × β → ENNReal) (hf : AEMeasurable f ((μ.prod ν).restrict T)) :
    ∫⁻ p in T, f p ∂μ.prod ν =
      ∫⁻ x, ∫⁻ y in Prod.mk x ⁻¹' T, f (x, y) ∂ν ∂μ := by sorry
