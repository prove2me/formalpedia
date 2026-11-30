-- Prove2me | Theorems.hex_ad.hex_9f.Thm_MeasureTheory_measurePreserving_piFinSnoc
-- name    : MeasureTheory.measurePreserving_piFinSnoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:18.722652+00:00
-- url     : https://prove2.me/theorems/ad9f7b72-4b07-50fb-912b-046e89711c7d
-- title:
--   Measure Theory: measure Preserving pi Fin Snoc
-- statement:
--   Last-coordinate splitting preserves a finite product of sigma-finite measures.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L71-L80
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L71-L80

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasureTheory

theorem MeasureTheory.measurePreserving_piFinSnoc {n : ℕ} {α : Fin (n + 1) → Type*}
    {m : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (MeasurableEquiv.piFinSnoc α)
      ((Measure.pi fun j : Fin n ↦ μ j.castSucc).prod (μ (Fin.last n))) (Measure.pi μ) := by sorry
