-- Prove2me | Theorems.hex_a2.hex_b3.Thm_Besicovitch_exists_compact_uniformDensitySet_measure_sdiff_lt_mul
-- name    : Besicovitch.exists_compact_uniformDensitySet_measure_sdiff_lt_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:44.945299+00:00
-- url     : https://prove2.me/theorems/a2b3e492-feaf-537c-8d62-e8e7bbb03092
-- title:
--   Besicovitch: exists compact uniform Density Set measure sdiff lt mul
-- statement:
--   The compact core can be chosen so that the discarded mass is a prescribed fraction of it.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L173-L218
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L173-L218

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

theorem Besicovitch.exists_compact_uniformDensitySet_measure_sdiff_lt_mul {A : Set X}
    (hA : MeasurableSet A) (hA_pos : 0 < μH[1] A) (hA_finite : μH[1] A ≠ ∞)
    {gamma alpha : ℝ} (hgamma : 0 ≤ gamma) (halpha : 0 < alpha)
    (hdensity : ∀ᵐ x ∂μH[1].restrict A,
      ENNReal.ofReal gamma < lowerOneDensity A x) :
    ∃ (m : ℕ) (F : Set X), IsCompact F ∧
      F ⊆ uniformDensitySet (μH[1].restrict A) A gamma m ∧
        μH[1] (A \ F) < ENNReal.ofReal alpha * μH[1] F := by sorry
