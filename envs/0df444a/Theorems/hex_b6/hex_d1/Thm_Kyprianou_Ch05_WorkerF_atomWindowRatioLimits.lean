-- Prove2me | Theorems.hex_b6.hex_d1.Thm_Kyprianou_Ch05_WorkerF_atomWindowRatioLimits
-- name    : Kyprianou.Ch05.WorkerF.atomWindowRatioLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:34.036871+00:00
-- url     : https://prove2.me/theorems/b6d10879-89c2-5c8e-8575-640c4b61863c
-- title:
--   atomWindowRatioLimits
-- statement:
--   At fixed window width, tail-ratio convergence gives the two limiting bounds.
-- source:
--   Kyprianou (2006), Exercise 5.8, creeping atom squeeze

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.atomWindowRatioLimits
    (H : ℝ → ℝ) (d a c h : ℝ)
    (hf : Tendsto (fun x => H (x+h)/H x) atTop (nhds (Real.exp (-a*h))))
    (hb : Tendsto (fun x => H (x-h)/H x) atTop (nhds (Real.exp (a*h)))) :
    Tendsto (fun x => c*d*((H (x-h)/H x)-1)/h) atTop
      (nhds (c*d*(Real.exp (a*h)-1)/h)) ∧
    Tendsto (fun x => d*(1-H (x+h)/H x)/(h*c)) atTop
      (nhds (d*(1-Real.exp (-a*h))/(h*c)))  := by
  sorry
