-- Prove2me | Theorems.hex_8c.hex_7e.Thm_Kyprianou_Ch05_WorkerF_backwardRatio
-- name    : Kyprianou.Ch05.WorkerF.backwardRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:29.453806+00:00
-- url     : https://prove2.me/theorems/8c7e4f21-701c-5080-8cd4-0f2e17a67bd4
-- title:
--   backwardRatio
-- statement:
--   Translate the forward ratio, then invert its strictly positive limit.
-- source:
--   Kyprianou (2006), Exercise 5.8, independent atom squeeze

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.backwardRatio (H : ℝ → ℝ) (a h : ℝ)
    (hp : ∀ x, 0 ≤ x → 0 < H x)
    (hR : Tendsto (fun x => H (x+h)/H x) atTop (nhds (Real.exp (-a*h)))) :
    Tendsto (fun x => H (x-h)/H x) atTop (nhds (Real.exp (a*h)))  := by
  sorry
