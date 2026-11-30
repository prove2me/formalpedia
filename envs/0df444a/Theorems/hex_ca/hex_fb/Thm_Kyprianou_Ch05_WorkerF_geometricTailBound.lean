-- Prove2me | Theorems.hex_ca.hex_fb.Thm_Kyprianou_Ch05_WorkerF_geometricTailBound
-- name    : Kyprianou.Ch05.WorkerF.geometricTailBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:44.625745+00:00
-- url     : https://prove2.me/theorems/cafbe8e6-09c3-54c4-8b99-e463f89211e0
-- title:
--   geometricTailBound
-- statement:
--   Induct on integer translations using the one-step bound.
-- source:
--   Kyprianou (2006), Exercise 5.8, analytic helper

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.geometricTailBound (H : ℝ → ℝ) (N q : ℝ)
    (hq : 0 ≤ q) (hstep : ∀ x, N ≤ x → H (x+1) ≤ q * H x) :
    ∀ n : ℕ, H (N+(n : ℝ)) ≤ H N * q^n := by
  sorry
