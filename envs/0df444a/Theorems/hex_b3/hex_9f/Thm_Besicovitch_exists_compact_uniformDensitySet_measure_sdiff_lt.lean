-- Prove2me | Theorems.hex_b3.hex_9f.Thm_Besicovitch_exists_compact_uniformDensitySet_measure_sdiff_lt
-- name    : Besicovitch.exists_compact_uniformDensitySet_measure_sdiff_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:10.996534+00:00
-- url     : https://prove2.me/theorems/b39f620d-99f1-5d3b-aa41-aa4671f15e11
-- title:
--   Besicovitch: exists compact uniform Density Set measure sdiff lt
-- statement:
--   A compact uniform-density piece can retain all but any prescribed positive mass.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L143-L170
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L143-L170

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
variable [SecondCountableTopology X]
variable [CompleteSpace X]

theorem Besicovitch.exists_compact_uniformDensitySet_measure_sdiff_lt {A : Set X}
    (hA : MeasurableSet A) {gamma : ℝ} (hgamma : 0 ≤ gamma)
    (hdensity : ∀ᵐ x ∂μH[1].restrict A,
      ENNReal.ofReal gamma < lowerOneDensity A x)
    (hfinite : μH[1] A ≠ ∞) {epsilon : ℝ≥0∞} (hepsilon : 0 < epsilon) :
    ∃ (m : ℕ) (F : Set X), IsCompact F ∧
      F ⊆ uniformDensitySet (μH[1].restrict A) A gamma m ∧ μH[1] (A \ F) < epsilon := by sorry
