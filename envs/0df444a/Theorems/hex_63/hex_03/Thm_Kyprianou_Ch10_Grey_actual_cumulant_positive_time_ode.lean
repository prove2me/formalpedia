-- Prove2me | Theorems.hex_63.hex_03.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_time_ode
-- name    : Kyprianou.Ch10.Grey.actual_cumulant_positive_time_ode
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:34:30.089961+00:00
-- url     : https://prove2.me/theorems/6303d02c-1938-5c8f-8012-0a25941511ba
-- title:
--   The actual cumulant solves an autonomous time ODE at positive parameters
-- statement:
--   The spatial time average turns composition into a moving interval integral. Invert its nonzero derivative to obtain the autonomous time derivative, including initial time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.actual_cumulant_positive_time_ode
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (hmass : ∀ t, 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤})
    (hTime : ∀ q > 0, Continuous (fun s : ℝ => (u s.toNNReal q : ℝ)))
    (hMono : ∀ t, Monotone (u t))
    (hS : ∀ s t θ, u (s + t) θ = u s (u t θ))
    (θ : Time) (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t) :
    let V := fun q : ℝ => ∫ s in (0:ℝ)..1, (u s.toNNReal q.toNNReal : ℝ)
    let U := fun s : ℝ => (u s.toNNReal θ : ℝ)
    HasDerivWithinAt U (((u 1 (u t.toNNReal θ) : ℝ) - U t) / deriv V (U t)) (Ici 0) t := by sorry
