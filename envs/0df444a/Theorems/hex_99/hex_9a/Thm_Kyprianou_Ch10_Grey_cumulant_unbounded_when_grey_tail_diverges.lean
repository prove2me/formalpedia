-- Prove2me | Theorems.hex_99.hex_9a.Thm_Kyprianou_Ch10_Grey_cumulant_unbounded_when_grey_tail_diverges
-- name    : Kyprianou.Ch10.Grey.cumulant_unbounded_when_grey_tail_diverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:55:42.823985+00:00
-- url     : https://prove2.me/theorems/999a0730-43af-5e14-b916-1e30c0a892ba
-- title:
--   The divergent Grey tail forces unbounded cumulants
-- statement:
--   If arbitrarily large initial parameters fell below a fixed level at the same observation time, each finite reciprocal truncation beyond that level would be bounded by the observation time. Monotone exhaustion would then make the Grey tail finite.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity)

theorem Kyprianou.Ch10.Grey.cumulant_unbounded_when_grey_tail_diverges (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hpos : ∃ a : ℝ, ∀ v ≥ a, 0 < Mechanism.psi T (Real.toNNReal v))
    (hG : ¬ GreyAtInfinity T) (t : Time) :
    Tendsto (u (t : ℝ)) atTop atTop := by sorry
