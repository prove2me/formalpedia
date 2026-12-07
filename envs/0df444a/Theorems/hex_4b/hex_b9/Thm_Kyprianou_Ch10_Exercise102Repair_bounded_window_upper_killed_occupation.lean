-- Prove2me | Theorems.hex_4b.hex_b9.Thm_Kyprianou_Ch10_Exercise102Repair_bounded_window_upper_killed_occupation
-- name    : Kyprianou.Ch10.Exercise102Repair.bounded_window_upper_killed_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:38:21.54002+00:00
-- url     : https://prove2.me/theorems/4bb9f5a6-4cd2-5750-9fff-cccf56fb85bb
-- title:
--   The reflected two-sided resolvent gives the one-sided killed potential on bounded tests
-- statement:
--   Combine strict path exhaustion with the reflected interval density and its limit as the remote barrier tends to infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove)

theorem Kyprianou.Ch10.Exercise102Repair.bounded_window_upper_killed_occupation
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Levy.PositiveJumpPaths Ω) (Z : Time → Ω → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hZ : ∀ t w, Z t w = X.path 0 w - X.path t w)
    (hstart : ∀ᵐ w ∂P, X.path 0 w = x)
    (hj : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hτ : Measurable (Levy.firstStrictNegative X.path))
    (hU : ∀ a : ℝ, Measurable (firstAbove X a))
    (hBound : ∀ (t : Time) (w : Ω),
      BddAbove ((fun r : Time => X.path r w) '' Icc (0 : Time) (t+1)))
    (W : ℝ → ℝ) (hWm : Measurable W) (hWn : ∀ y, 0 ≤ W y)
    (hWmono : MonotoneOn W (Ici 0))
    (hWp : ∀ a : ℝ, 0 < a → 0 < W a)
    (hRatio : Tendsto (fun a : ℝ => W (a-x) / W a) atTop (𝓝 1))
    (hInterval : ∀ (a z : ℝ), 0 < a → 0 ≤ z → z ≤ a →
      ∀ A : Set ℝ, MeasurableSet A →
        ((volume.restrict (Icc (0 : ℝ) a)).withDensity
          (fun y => ENNReal.ofReal (killedIntervalDensity W a z y))) A =
        ∫⁻ t : Time, P {w | (t : WithTop Time) <
          min (tauMinus (shifted Z z) 0 w) (tauPlus (shifted Z z) a w) ∧
          shifted Z z t w ∈ A} ∂positiveTimeLebesgue)
    (B : Set ℝ) (hB : MeasurableSet B) (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ t : Time, P {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
      X.path t w ∈ B ∩ Icc (0 : ℝ) R} ∂positiveTimeLebesgue) =
    ∫⁻ y in B ∩ Icc (0 : ℝ) R, ENNReal.ofReal (W y - W (y-x)) := by sorry
