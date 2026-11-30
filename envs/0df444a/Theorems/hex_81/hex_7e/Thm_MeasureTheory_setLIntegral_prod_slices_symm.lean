-- Prove2me | Theorems.hex_81.hex_7e.Thm_MeasureTheory_setLIntegral_prod_slices_symm
-- name    : MeasureTheory.setLIntegral_prod_slices_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:27.057386+00:00
-- url     : https://prove2.me/theorems/817e0a49-2ac3-4ec4-9e8f-8b4b9d0efa39
-- title:
--   Measure Theory: set LIntegral prod slices symm
-- statement:
--   Symmetric Tonelli theorem for a nonnegative integral restricted to a measurable subset `T`
--   of a product. The inner integral is over the section `{x | (x, y) ∈ T}`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L75-L90
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L75-L90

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

theorem MeasureTheory.setLIntegral_prod_slices_symm
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (T : Set (α × β)) (hT : MeasurableSet T)
    (f : α × β → ENNReal) (hf : AEMeasurable f ((μ.prod ν).restrict T)) :
    ∫⁻ p in T, f p ∂μ.prod ν =
      ∫⁻ y, ∫⁻ x in Prod.mk y ⁻¹' (Prod.swap ⁻¹' T), f (x, y) ∂μ ∂ν := by sorry
