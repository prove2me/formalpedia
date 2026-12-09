-- Prove2me | Theorems.hex_b2.hex_d1.Thm_Renaud2019_Parisian_Bridges_m4DelayedCashFatou
-- name    : Renaud2019.Parisian.Bridges.m4DelayedCashFatou
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:49:12.20647+00:00
-- url     : https://prove2.me/theorems/b2d12852-2961-56d5-a426-089fd48afa79
-- title:
--   A Fatou bound for funded delayed payout clocks
-- statement:
--   Payment clocks converge and the original continuous discount is bounded by the delayed weight; apply Fatou to the actual cash-level integral.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.LiminfLimsup

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- If delayed payment clocks converge and their time-wise weights
dominate the weights of the original policy, then the original
integrated cash is no greater than the liminf of the delayed cash. -/

theorem Renaud2019.Parisian.Bridges.m4DelayedCashFatou {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (T : E → ℝ≥0∞) (Tn : ℕ → E → ℝ≥0∞)
    (d : E → ℝ≥0 → ℝ≥0∞) (dn : ℕ → E → ℝ≥0 → ℝ≥0∞)
    (hT : ∀ z, Tendsto (fun n => Tn n z) atTop (𝓝 (T z)))
    (hd : ∀ z, Continuous (d z))
    (hD : ∀ n z u, d z u ≤ dn n z u)
    (hm : ∀ n, Measurable (fun z => if Tn n z < ⊤ then dn n z (Tn n z).toNNReal else 0)) :
    (∫⁻ z, if T z < ⊤ then d z (T z).toNNReal else 0 ∂μ) ≤
      liminf (fun n => ∫⁻ z, if Tn n z < ⊤ then dn n z (Tn n z).toNNReal else 0 ∂μ) atTop := by sorry
