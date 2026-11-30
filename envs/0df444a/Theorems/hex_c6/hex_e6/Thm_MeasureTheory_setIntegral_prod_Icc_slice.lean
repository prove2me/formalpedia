-- Prove2me | Theorems.hex_c6.hex_e6.Thm_MeasureTheory_setIntegral_prod_Icc_slice
-- name    : MeasureTheory.setIntegral_prod_Icc_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:36.095729+00:00
-- url     : https://prove2.me/theorems/c6e66631-dd9d-4d35-bdbb-904a0223d407
-- title:
--   Measure Theory: set Integral prod Icc slice
-- statement:
--   Fubini's theorem for the region between two graphs, in the closed-interval convention.
--   This is the `Icc` companion of `regionBetween`; see `measurableSet_region_between_cc`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L162-L178
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L162-L178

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

theorem MeasureTheory.setIntegral_prod_Icc_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [SigmaFinite μ]
    {s : Set α} (hs : MeasurableSet s)
    {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (f : α × ℝ → E)
    (hf : IntegrableOn f {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)} (μ.prod volume)) :
    ∫ p in {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}, f p ∂μ.prod volume =
      ∫ x in s, ∫ t in Icc (lo x) (hi x), f (x, t) ∂volume ∂μ := by sorry
