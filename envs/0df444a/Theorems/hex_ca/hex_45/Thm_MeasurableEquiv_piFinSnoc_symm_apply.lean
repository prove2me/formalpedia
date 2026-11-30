-- Prove2me | Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
-- name    : MeasurableEquiv.piFinSnoc_symm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:38:52.67012+00:00
-- url     : https://prove2.me/theorems/ca45dad4-da40-44e9-86d0-7fe7066dfb18
-- title:
--   Measurable Equiv: pi Fin Snoc symm apply
-- statement:
--   The Measurable Equiv construction uses the pi Fin Snoc symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L61-L64
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L61-L64

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasurableEquiv

theorem MeasurableEquiv.piFinSnoc_symm_apply {n : ℕ} (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)]
    (f : ∀ i, α i) :
    (piFinSnoc α).symm f = (Fin.init f, f (Fin.last n)) := by sorry

attribute [defeq] MeasurableEquiv.piFinSnoc_symm_apply
