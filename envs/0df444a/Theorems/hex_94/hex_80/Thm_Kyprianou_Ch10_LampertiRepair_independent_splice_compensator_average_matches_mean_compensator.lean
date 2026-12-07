-- Prove2me | Theorems.hex_94.hex_80.Thm_Kyprianou_Ch10_LampertiRepair_independent_splice_compensator_average_matches_mean_compensator
-- name    : Kyprianou.Ch10.LampertiRepair.independent_splice_compensator_average_matches_mean_compensator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:25:16.188489+00:00
-- url     : https://prove2.me/theorems/94806c27-3892-57e2-a2db-4d911b42d052
-- title:
--   Averaging the independent splice commutes with the compensated test
-- statement:
--   On each fixed original path, Fubini swaps the appended-copy expectation and the finite operational integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.independent_splice_compensator_average_matches_mean_compensator {ξ : Type} [MeasurableSpace ξ] (Q : Measure ξ) [IsFiniteMeasure Q]
    (D : ℝ × ξ → ℝ) (a ψ : ℝ) (ha : 0 ≤ a)
    (hA : Integrable (fun z => D (a,z)) Q)
    (hJ : Integrable D ((volume.restrict (Ioc 0 a)).prod Q)) :
    let G (t : ℝ) := ∫ z, D (t,z) ∂Q
    (∫ z, D (a,z) - ψ * (∫ t in (0:ℝ)..a, D (t,z)) ∂Q) =
      G a - ψ * (∫ t in (0:ℝ)..a, G t) := by sorry
