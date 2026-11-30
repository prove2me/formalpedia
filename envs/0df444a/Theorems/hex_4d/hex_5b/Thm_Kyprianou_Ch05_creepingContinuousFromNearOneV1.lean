-- Prove2me | Theorems.hex_4d.hex_5b.Thm_Kyprianou_Ch05_creepingContinuousFromNearOneV1
-- name    : Kyprianou.Ch05.creepingContinuousFromNearOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:07:21.560929+00:00
-- url     : https://prove2.me/theorems/4d5bd336-7360-4d0c-9468-246837018a19
-- title:
--   creepingContinuousFromNearOneV1
-- statement:
--   The accepted increment inequality controls both sides of each point by the probability at the absolute spatial gap. Treat zero using p(0)=1 and conclude by the metric continuity criterion.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingContinuousFromNearOneV1
    (p : ℝ → ℝ) (hZero : p 0 = 1)
    (hBound : ∀ t : ℝ, 0 ≤ t → 0 ≤ p t ∧ p t ≤ 1)
    (hMarkov : ∀ a b : ℝ, 0 < a → 0 < b →
      p a * p b ≤ p (a+b) ∧ p (a+b) ≤ p a * p b + 1 - p b)
    (hLim : Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1)) :
    ContinuousOn p (Ici (0 : ℝ)) := by sorry
