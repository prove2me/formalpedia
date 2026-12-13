-- Prove2me | Theorems.hex_4d.hex_ff.Thm_RefractedLevy2010_Bridges_uniformWeightedDerivativeLimit
-- name    : RefractedLevy2010.Bridges.uniformWeightedDerivativeLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:30:08.170649+00:00
-- url     : https://prove2.me/theorems/4dff4918-dac6-53ff-8520-ec57d310baf7
-- title:
--   Uniform convergence preserves weighted monotone derivative integrals
-- statement:
--   Use integration by parts with the fixed limit weight. The varying-weight error is bounded by its uniform error times the total variation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000

theorem RefractedLevy2010.Bridges.uniformWeightedDerivativeLimit (F G : ℝ → ℝ) (Fn Gn : ℕ → ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (hFn : ∀ n, AbsolutelyContinuousOnInterval (Fn n) a b)
    (hGn : ∀ n, ContinuousOn (Gn n) (uIcc a b))
    (hMon : ∀ n, Monotone (Fn n))
    (hFu : TendstoUniformlyOn Fn F atTop (uIcc a b))
    (hGu : TendstoUniformlyOn Gn G atTop (uIcc a b)) :
    Tendsto (fun n => ∫ s in a..b, Gn n s*deriv (Fn n) s) atTop
      (𝓝 (∫ s in a..b, G s*deriv F s))  := by sorry
