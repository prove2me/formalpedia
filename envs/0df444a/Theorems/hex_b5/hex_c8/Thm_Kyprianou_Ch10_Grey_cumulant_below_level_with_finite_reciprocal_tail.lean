-- Prove2me | Theorems.hex_b5.hex_c8.Thm_Kyprianou_Ch10_Grey_cumulant_below_level_with_finite_reciprocal_tail
-- name    : Kyprianou.Ch10.Grey.cumulant_below_level_with_finite_reciprocal_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:55:21.68936+00:00
-- url     : https://prove2.me/theorems/b5c8837b-5f20-5b83-9492-021dfaf60656
-- title:
--   A finite reciprocal tail forces the cumulant below a given higher level
-- statement:
--   If the final cumulant were above the higher level, the no-upcrossing barrier places the whole path within the positive strip from that level to the initial parameter. ODE separation forces elapsed time to be bounded by the reciprocal tail, a contradiction.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (inversePositiveMechanism)

theorem Kyprianou.Ch10.Grey.cumulant_below_level_with_finite_reciprocal_tail (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {a b t : ℝ}
    (ht : 0 ≤ t) (hab : a < b)
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hpos : ∀ v ≥ a, 0 < Mechanism.psi T (Real.toNNReal v))
    (htail : (∫⁻ v in Ici a, inversePositiveMechanism T (Real.toNNReal v)
      ∂(volume : Measure ℝ)) < ENNReal.ofReal t) :
    u t θ < b := by sorry
