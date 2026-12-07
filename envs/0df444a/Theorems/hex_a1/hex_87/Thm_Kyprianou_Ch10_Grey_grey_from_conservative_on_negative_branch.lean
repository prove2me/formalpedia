-- Prove2me | Theorems.hex_a1.hex_87.Thm_Kyprianou_Ch10_Grey_grey_from_conservative_on_negative_branch
-- name    : Kyprianou.Ch10.Grey.grey_from_conservative_on_negative_branch
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:22:43.328705+00:00
-- url     : https://prove2.me/theorems/a187361e-6881-5079-b233-f5a3d19fa217
-- title:
--   Conservativeness forces Grey divergence on the negative branch
-- statement:
--   Use zero-parameter continuity to confine the small positive-initial-parameter flow to a nonzero strip. If the reciprocal integral were finite, separation would bound elapsed time, contradicting arbitrarily large time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.grey_from_conservative_on_negative_branch {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T)
    (hc : ConservativePopulation Y) (ε : ℝ) (hε : 0 < ε)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc 0 ε))
    (hneg : ∀ v ∈ Ioc (0 : ℝ) ε, Mechanism.psi T (Real.toNNReal v) < 0) :
    GreyNearZeroDivergence T := by sorry
