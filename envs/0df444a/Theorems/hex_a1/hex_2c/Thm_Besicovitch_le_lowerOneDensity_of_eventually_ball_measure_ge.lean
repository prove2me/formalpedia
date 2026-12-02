-- Prove2me | Theorems.hex_a1.hex_2c.Thm_Besicovitch_le_lowerOneDensity_of_eventually_ball_measure_ge
-- name    : Besicovitch.le_lowerOneDensity_of_eventually_ball_measure_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:34.723095+00:00
-- url     : https://prove2.me/theorems/a12c60a2-1772-53bf-9964-3adb703b33be
-- title:
--   Besicovitch: le lower One Density of eventually ball measure ge
-- statement:
--   An eventual lower ball-mass bound gives the corresponding lower-density bound.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityLocalization.lean#L34-L53
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Measure/DensityLocalization.lean#L34-L53

module
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Definitions.hex_f0.hex_19.Def_Besicovitch_Rectifiability_Straight
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Definitions.hex_d1.hex_a1.Def_Besicovitch_Measure_DensityLocalization
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.le_lowerOneDensity_of_eventually_ball_measure_ge
    {s : Set X} {x : X}
    {beta scale : ℝ} (hbeta : 0 ≤ beta) (hscale : 0 < scale)
    (hmass : ∀ r : ℝ, 0 < r → r < scale →
      ENNReal.ofReal (2 * beta * r) ≤ μH[1] (s ∩ Metric.ball x r)) :
    ENNReal.ofReal beta ≤ lowerOneDensity s x := by sorry
