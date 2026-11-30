-- Prove2me | Theorems.hex_92.hex_44.Thm_Kyprianou_Ch05_creepingNearOneFromRootBoundV1
-- name    : Kyprianou.Ch05.creepingNearOneFromRootBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:05:30.019307+00:00
-- url     : https://prove2.me/theorems/9244ab35-0b2c-5bc7-965a-b4ce7dbfb1a3
-- title:
--   creepingNearOneFromRootBoundV1
-- statement:
--   The high root H satisfies H(1-H)=1-p(x) and H is at least one half. Therefore 1-H is bounded by twice the deficiency, giving the right limit.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingNearOneFromRootBoundV1
    (p : ℝ → ℝ)
    (hBound : ∀ t : ℝ, 0 < t → p t ≤ 1)
    (hNear : ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, c < 1 →
      ∃ h ∈ Ioo (0 : ℝ) δ, c < p h)
    (hHigh : ∀ x : ℝ, 0 < x → 3/4 < p x →
      ∀ y : ℝ, 0 < y → y ≤ x → 1/2 + Real.sqrt (p x-3/4) ≤ p y) :
    Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by sorry
