-- Prove2me | Theorems.hex_51.hex_d3.Thm_MeasureTheory_setIntegral_prod_Icc_slice_volume
-- name    : MeasureTheory.setIntegral_prod_Icc_slice_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:36.583834+00:00
-- url     : https://prove2.me/theorems/51d38ef3-250e-5a90-92a6-efc7716394a6
-- title:
--   Measure Theory: set Integral prod Icc slice volume
-- statement:
--   Volume form of `setIntegral_prod_Icc_slice`, matching the product `MeasureSpace`
--   instance on `α × ℝ`. Local convenience, not intended for Mathlib.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L183-L193
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L183-L193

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
variable {α : Type*} [MeasurableSpace α]
omit [MeasurableSpace α]

theorem MeasureTheory.setIntegral_prod_Icc_slice_volume
    {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} (hs : MeasurableSet s)
    {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (f : α × ℝ → E)
    (hf : IntegrableOn f {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}) :
    ∫ p in {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}, f p =
      ∫ x in s, ∫ t in Icc (lo x) (hi x), f (x, t) := by sorry
