-- Prove2me | Theorems.hex_80.hex_c6.Thm_Kyprianou_Ch10_Grey_bounded_reciprocal_truncations_bound_tail
-- name    : Kyprianou.Ch10.Grey.bounded_reciprocal_truncations_bound_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:50:55.893954+00:00
-- url     : https://prove2.me/theorems/80c6b61c-1f71-51b0-8b7a-f0f2ddf3a95f
-- title:
--   Uniform reciprocal truncation bounds control the Grey tail
-- statement:
--   Convert each nonnegative interval integral to an extended integral and exhaust the half-line monotonically, ignoring the null lower endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.bounded_reciprocal_truncations_bound_tail (T : Mechanism.Parameters) {a B : ℝ}
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hpos : ∀ v ≥ a, 0 < Mechanism.psi T (Real.toNNReal v))
    (hB : ∀ b > a, (∫ v in a..b, (Mechanism.psi T (Real.toNNReal v))⁻¹) ≤ B) :
    (∫⁻ v in Ici a, Kyprianou.Ch10.StageD.inversePositiveMechanism T (Real.toNNReal v)
      ∂(volume : Measure ℝ)) ≤ ENNReal.ofReal B := by sorry
