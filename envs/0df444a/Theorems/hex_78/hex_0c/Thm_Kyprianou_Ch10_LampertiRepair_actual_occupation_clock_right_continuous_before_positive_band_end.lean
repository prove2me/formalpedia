-- Prove2me | Theorems.hex_78.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_actual_occupation_clock_right_continuous_before_positive_band_end
-- name    : Kyprianou.Ch10.LampertiRepair.actual_occupation_clock_right_continuous_before_positive_band_end
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:11:44.091027+00:00
-- url     : https://prove2.me/theorems/780c8468-b24b-5e4f-97f5-477405b2e613
-- title:
--   The true occupation clock is right continuous at strict interior times of a finite positive band
-- statement:
--   On a common physical band the true occupation agrees with a clipped integrable primitive. That primitive is continuous, so the actual clock has the same right limit inside the band.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_occupation_clock_right_continuous_before_positive_band_end
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hY : Measurable (fun t : Time => Y t w))
    (d D : Time) (hd : 0 < d) (hdD : d ≤ D)
    (hBand : ∀ s ≤ b, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass))
    (t : Time) (ht : t < b) :
    ContinuousWithinAt (Clock.occupation Y w) (Ici t) t := by sorry
