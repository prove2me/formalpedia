-- Prove2me | Theorems.hex_c6.hex_dc.Thm_Besicovitch_uniformDensitySet_ball_measure_gt
-- name    : Besicovitch.uniformDensitySet_ball_measure_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:57.718589+00:00
-- url     : https://prove2.me/theorems/c6dce67f-53fd-5d05-843b-f39f6a4805a4
-- title:
--   Besicovitch: uniform Density Set ball measure gt
-- statement:
--   Membership at level `γ` gives strict ball bounds at every lower nonnegative level.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensity.lean#L78-L101
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/UniformDensity.lean#L78-L101

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

theorem Besicovitch.uniformDensitySet_ball_measure_gt {mu : Measure X}
    {A : Set X} {β γ : ℝ}
    {m : ℕ} {x : X} (hβ : 0 ≤ β) (hβγ : β < γ)
    (hx : x ∈ uniformDensitySet mu A γ m) {r : ℝ} (hr : 0 < r)
    (hr_small : r < 1 / (m + 1 : ℝ)) :
    ENNReal.ofReal (2 * β * r) < mu (Metric.ball x r) := by sorry
