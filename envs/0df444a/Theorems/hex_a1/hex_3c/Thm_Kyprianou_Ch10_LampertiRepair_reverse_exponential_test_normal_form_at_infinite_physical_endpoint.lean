-- Prove2me | Theorems.hex_a1.hex_3c.Thm_Kyprianou_Ch10_LampertiRepair_reverse_exponential_test_normal_form_at_infinite_physical_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_infinite_physical_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:25:29.034489+00:00
-- url     : https://prove2.me/theorems/a13c142e-84e7-5742-9488-3e8f6c08735a
-- title:
--   The normalized reverse exponential test has the exact compensation at an infinite physical endpoint
-- statement:
--   Before total occupation the strict reverse clock recovers the level. With finite total occupation the original signed primitive converges to the full stopped operational primitive, and the zero extension gives the endpoint test.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IsLUB
import Mathlib.Probability.Martingale.Basic

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_infinite_physical_endpoint {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hYm : Measurable (fun t : Time => Y t w))
    (hBand : ∀ t : Time, ∃ d D : Time, 0 < d ∧ d ≤ D ∧
      ∀ s ≤ t, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass))
    (q a : Time) (hq : 0 < q) (c : ℝ)
    (hIntegrable : Progeny.total Y w ≠ ⊤ → IntegrableOn
      (fun r : ℝ => (Y r.toNNReal w).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal))))
      (Ioi 0) volume) :
    let A := Clock.occupation Y w
    let θ := Clock.inverse A
    let K (r : ℝ) := (Y r.toNNReal w).toReal *
      (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))
    let U (s : Mass) := if θ s = ⊤ then 0 else Y (θ s).toNNReal w
    let R := if θ a = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K r else
      (expNegMass q (Y (θ a).toNNReal w)).toReal - ∫ r in Ioc (0 : ℝ) (θ a).toReal, K r
    R = (expNegMass q (U a)).toReal -
      c * ∫ s in Ioc (0 : ℝ) (min (a : Mass) (Progeny.total Y w)).toReal,
        (expNegMass q (U (ENNReal.ofReal s))).toReal := by
  sorry
