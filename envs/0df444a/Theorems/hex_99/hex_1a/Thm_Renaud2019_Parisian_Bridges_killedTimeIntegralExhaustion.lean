-- Prove2me | Theorems.hex_99.hex_1a.Thm_Renaud2019_Parisian_Bridges_killedTimeIntegralExhaustion
-- name    : Renaud2019.Parisian.Bridges.killedTimeIntegralExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:27.786306+00:00
-- url     : https://prove2.me/theorems/991a2e1e-f70d-5cda-8cfc-f76cbda15ce1
-- title:
--   Discounted killed-time integral converges under lower-barrier exhaustion
-- statement:
--   Apply monotone convergence to the time-path product as the excluded lower passage recedes.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.killedTimeIntegralExhaustion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (M : Measure ℝ≥0) (A : ℕ → Ω → ℝ≥0∞)
    (hA : ∀ n, Measurable (A n))
    (hm : ∀ w, Monotone (fun n => A n w))
    (hc : ∀ w (t : ℝ≥0), ∃ n, (t:ℝ≥0∞) < A n w)
    (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable g)
    (d : ℝ≥0 → ℝ≥0∞) (hd : Measurable d) :
    Tendsto (fun n => ∫⁻ t, d t *
      (∫⁻ w, if (t:ℝ≥0∞) < A n w then g (t,w) else 0 ∂P) ∂M) atTop
      (𝓝 (∫⁻ t, d t * (∫⁻ w, g (t,w) ∂P) ∂M)) := by sorry
