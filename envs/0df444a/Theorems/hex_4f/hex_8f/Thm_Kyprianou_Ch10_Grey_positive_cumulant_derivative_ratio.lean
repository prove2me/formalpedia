-- Prove2me | Theorems.hex_4f.hex_8f.Thm_Kyprianou_Ch10_Grey_positive_cumulant_derivative_ratio
-- name    : Kyprianou.Ch10.Grey.positive_cumulant_derivative_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T12:54:03.744586+00:00
-- url     : https://prove2.me/theorems/4f8f7240-cf22-5c57-bba9-d02ae900a711
-- title:
--   The actual positive cumulant derivative is the ratio of mechanism values
-- statement:
--   Integrate the reciprocal mechanism along the positive cumulant trajectory and differentiate the separated flow with respect to the initial parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_cumulant_derivative_ratio (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hψc : ContinuousOn (fun r : ℝ => Mechanism.psi T r.toNNReal) (Ioi 0))
    (hψp : ∀ r : ℝ, 0 < r → 0 < Mechanism.psi T r.toNNReal)
    (hup : ∀ t : ℝ, 0 ≤ t → ∀ θ : Time, 0 < θ → 0 < u t θ)
    (t : ℝ) (ht : 0 ≤ t) (q k : ℝ) (hq : 0 < q)
    (hd : HasDerivAt (fun r : ℝ => u t r.toNNReal) k q) :
    k = Mechanism.psi T (u t q.toNNReal).toNNReal / Mechanism.psi T q.toNNReal := by sorry
