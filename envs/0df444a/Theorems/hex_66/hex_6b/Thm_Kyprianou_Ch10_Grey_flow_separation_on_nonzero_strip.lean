-- Prove2me | Theorems.hex_66.hex_6b.Thm_Kyprianou_Ch10_Grey_flow_separation_on_nonzero_strip
-- name    : Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:16:41.518786+00:00
-- url     : https://prove2.me/theorems/666baad8-c9d9-5dfa-90f7-8d325466184c
-- title:
--   Separation of the branching cumulant flow away from mechanism zeros
-- statement:
--   On a compact nonzero strip, apply the chain rule to the integral of the reciprocal mechanism along the actual branching cumulant to recover elapsed time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time)
    {a b s t : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc a b))
    (hne : ∀ v ∈ Icc a b, Mechanism.psi T (Real.toNNReal v) ≠ 0)
    (hstrip : ∀ r ∈ Icc s t, u r θ ∈ Icc a b) :
    (∫ v in u s θ..u t θ, (-Mechanism.psi T (Real.toNNReal v))⁻¹) = t - s := by sorry
