-- Prove2me | Theorems.hex_8a.hex_b2.Thm_Kyprianou_Ch05_WorkerF_atomWindowRatioBounds
-- name    : Kyprianou.Ch05.WorkerF.atomWindowRatioBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:38.557472+00:00
-- url     : https://prove2.me/theorems/8ab26b5d-9a1e-4023-af2e-50f37e8dc658
-- title:
--   atomWindowRatioBounds
-- statement:
--   Convert integrated creeping window bounds into normalised pointwise bounds.
-- source:
--   Kyprianou (2006), Exercise 5.8, creeping atom squeeze

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.atomWindowRatioBounds
    (p H : ℝ → ℝ) (d c h x : ℝ) (hh : 0 < h) (hc : 0 < c)
    (hH : 0 < H x)
    (hF : h*c*p x ≤ d*(H x-H (x+h)))
    (hB : c*d*(H (x-h)-H x) ≤ h*p x) :
    c*d*((H (x-h)/H x)-1)/h ≤ p x/H x ∧
    p x/H x ≤ d*(1-H (x+h)/H x)/(h*c)  := by
  sorry
