-- Prove2me | Theorems.hex_ae.hex_ce.Thm_Kyprianou_Ch10_Bridges_early_clock_loss_ratio_limit
-- name    : Kyprianou.Ch10.Bridges.early_clock_loss_ratio_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:34:12.32747+00:00
-- url     : https://prove2.me/theorems/aece8547-e1f3-5ae4-899a-8c432845bf94
-- title:
--   The early-clock loss ratio has the slope times mean-capped-lifetime limit
-- statement:
--   Normalize the numerator by the clock rate and the denominator by the right-inverse rate. The separate secant limits and the slope give the stated product.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.early_clock_loss_ratio_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) μ)
    (x : Time) (hx : 0 < x) (Φ : Time → Time)
    (hΦ : Tendsto Φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (ρ : ℝ)
    (hρ : Tendsto (fun q : Time => (q : ℝ) / (Φ q : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ρ)) :
    Tendsto (fun q : Time =>
      (∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂μ) /
      (1 - Real.exp (-((Φ q : ℝ) * (x : ℝ)))))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds ((∫ w, (Z w : ℝ) ∂μ) / (x : ℝ) * ρ)) := by sorry
