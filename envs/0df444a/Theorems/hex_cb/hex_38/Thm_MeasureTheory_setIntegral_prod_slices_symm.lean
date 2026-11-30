-- Prove2me | Theorems.hex_cb.hex_38.Thm_MeasureTheory_setIntegral_prod_slices_symm
-- name    : MeasureTheory.setIntegral_prod_slices_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:26.548666+00:00
-- url     : https://prove2.me/theorems/cb38b5df-abf2-5ec6-a732-9bd255768158
-- title:
--   Measure Theory: set Integral prod slices symm
-- statement:
--   Symmetric Fubini theorem for an integrable function restricted to a measurable subset `T`
--   of a product. The inner integral is over the section `{x | (x, y) ∈ T}`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L114-L129
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L114-L129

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

theorem MeasureTheory.setIntegral_prod_slices_symm
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (T : Set (α × β)) (hT : MeasurableSet T)
    (f : α × β → E) (hf : IntegrableOn f T (μ.prod ν)) :
    ∫ p in T, f p ∂μ.prod ν =
      ∫ y, ∫ x in Prod.mk y ⁻¹' (Prod.swap ⁻¹' T), f (x, y) ∂μ ∂ν := by sorry
