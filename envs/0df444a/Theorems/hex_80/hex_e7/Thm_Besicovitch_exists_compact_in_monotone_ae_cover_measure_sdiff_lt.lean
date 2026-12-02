-- Prove2me | Theorems.hex_80.hex_e7.Thm_Besicovitch_exists_compact_in_monotone_ae_cover_measure_sdiff_lt
-- name    : Besicovitch.exists_compact_in_monotone_ae_cover_measure_sdiff_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:42.238464+00:00
-- url     : https://prove2.me/theorems/80e7ae6a-8465-5257-b193-eda78e5232f0
-- title:
--   Besicovitch: exists compact in monotone ae cover measure sdiff lt
-- statement:
--   An almost-everywhere increasing measurable exhaustion contains a compact core losing less than
--   any prescribed positive mass.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/CompactExhaustion.lean#L31-L87
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/CompactExhaustion.lean#L31-L87

module
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open Besicovitch
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [T2Space X]

theorem Besicovitch.exists_compact_in_monotone_ae_cover_measure_sdiff_lt {mu : Measure X}
    [Measure.InnerRegularCompactLTTop mu] {A : Set X} (hA : MeasurableSet A)
    (hA_finite : mu A ≠ ∞) {G : ℕ → Set X} (hG_measurable : ∀ n, MeasurableSet (G n))
    (hG_subset : ∀ n, G n ⊆ A) (hG_mono : Monotone G)
    (hcovered : ∀ᵐ x ∂mu.restrict A, x ∈ ⋃ n, G n)
    {epsilon : ℝ≥0∞} (hepsilon : 0 < epsilon) :
    ∃ (n : ℕ) (F : Set X), IsCompact F ∧ F ⊆ G n ∧ mu (A \ F) < epsilon := by sorry
