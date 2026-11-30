-- Prove2me | Theorems.hex_57.hex_60.Thm_Kyprianou_Ch05_WorkerF_limitOfWindowBounds
-- name    : Kyprianou.Ch05.WorkerF.limitOfWindowBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:45.947586+00:00
-- url     : https://prove2.me/theorems/576019e5-b8f5-54f5-a654-1df362b6757d
-- title:
--   limitOfWindowBounds
-- statement:
--   Use the order characterization of convergence and choose one window for each strict upper or lower bound.
-- source:
--   Kyprianou (2006), Exercise 5.8, analytic helper

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.limitOfWindowBounds {ι : Type} (l : Filter ι) [NeBot l]
    (q : ℝ → ℝ) (lo hi : ι → ℝ) (L R : ι → ℝ → ℝ) (a : ℝ)
    (hlo : Tendsto lo l (nhds a)) (hhi : Tendsto hi l (nhds a))
    (hL : ∀ i, Tendsto (L i) atTop (nhds (lo i)))
    (hR : ∀ i, Tendsto (R i) atTop (nhds (hi i)))
    (hBound : ∀ i, ∀ᶠ x in atTop, L i x ≤ q x ∧ q x ≤ R i x) :
    Tendsto q atTop (nhds a) := by
  sorry
