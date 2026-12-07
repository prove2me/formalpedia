-- Prove2me | Theorems.hex_7a.hex_9d.Thm_Kyprianou_Ch10_LampertiRepair_actual_signed_reverse_clock_transport_at_finite_compensated_cutoff
-- name    : Kyprianou.Ch10.LampertiRepair.actual_signed_reverse_clock_transport_at_finite_compensated_cutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:12:03.761327+00:00
-- url     : https://prove2.me/theorems/7a9d194a-9573-540c-9347-0ebd7d4fc1e7
-- title:
--   The actual reverse-clock signed compensation extends to a finite cutoff with finite occupation
-- statement:
--   On each earlier positive band, signed clock substitution and the extended Laplace kernel identify the actual unclamped operational integrand. Exact left occupation continuity extends equality to the finite physical cutoff.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_signed_reverse_clock_transport_at_finite_compensated_cutoff
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hY : Measurable (fun t : Time => Y t w)) (hFin : Clock.occupation Y w b ≠ ⊤)
    (q : Time) (hq : 0 < q) (c : ℝ)
    (hBand : ∀ t < b, ∃ d D : Time, 0 < d ∧ d ≤ D ∧
      ∀ s ≤ t, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass)) :
    (∫ r in Ioc (0 : ℝ) (b : ℝ), (Y r.toNNReal w).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))) =
      c * ∫ s in Ioc (0 : ℝ) (Clock.occupation Y w b).toReal,
        (expNegMass q (Y (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)).toNNReal w)).toReal := by sorry
