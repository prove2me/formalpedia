-- Prove2me | Theorems.hex_b1.hex_b4.Thm_Besicovitch_uniformDensitySet_mono_level
-- name    : Besicovitch.uniformDensitySet_mono_level
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:10.948375+00:00
-- url     : https://prove2.me/theorems/b1b42276-7305-5e78-bf35-950abe7faa79
-- title:
--   Besicovitch: uniform Density Set mono level
-- statement:
--   Lowering the density level enlarges a uniform density set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L39-L47
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensityCompact.lean#L39-L47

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

theorem Besicovitch.uniformDensitySet_mono_level {mu : Measure X}
    {A : Set X} {beta gamma : ℝ}
    {m : ℕ} (hbeta_gamma : beta ≤ gamma) :
    uniformDensitySet mu A gamma m ⊆ uniformDensitySet mu A beta m := by sorry
