-- Prove2me | Theorems.hex_8a.hex_f0.Thm_regularAdmissibleMaximumClockPositiveRescaleV1
-- name    : regularAdmissibleMaximumClockPositiveRescaleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:33:39.529264+00:00
-- url     : https://prove2.me/theorems/8af0b7aa-b85a-5a38-b301-b7a1bd13c0b4
-- title:
--   Positive rescaling of a regular admissible maximum local-time clock
-- statement:
--   Multiplying a regular maximum local-time clock by a strictly positive deterministic factor preserves its admissibility, including Stieltjes support, adaptedness, and stopped regeneration. The inverse at level t is the old inverse at t/c.
-- source:
--   Kyprianou (2006), Chapter 6 local time, ladder clocks, and Exercise 7.4.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem regularAdmissibleMaximumClockPositiveRescaleV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hReg : IsRegularFor P X 0 (Ici 0)) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (c : NNReal) (hc : 0 < c) :
    IsAdmissibleLocalTimeAtMaximum P F X (fun t w => c*L t w) ∧
      ∀ (t : NNReal) (w : Ω), inverseLocalTime (fun t z => c*L t z) t w = inverseLocalTime L (t/c) w := by sorry
