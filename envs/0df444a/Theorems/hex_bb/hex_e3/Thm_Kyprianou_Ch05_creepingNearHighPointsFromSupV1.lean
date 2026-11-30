-- Prove2me | Theorems.hex_bb.hex_e3.Thm_Kyprianou_Ch05_creepingNearHighPointsFromSupV1
-- name    : Kyprianou.Ch05.creepingNearHighPointsFromSupV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:05:31.009718+00:00
-- url     : https://prove2.me/theorems/bbe3f8ad-5799-4831-866e-58d77958b48c
-- title:
--   creepingNearHighPointsFromSupV1
-- statement:
--   Use the right limit of the local supremum and extract a point above any fixed threshold below one.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingNearHighPointsFromSupV1
    (p : ℝ → ℝ)
    (hlim : Tendsto (fun ε : ℝ => sSup (p '' Ioo (0 : ℝ) ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1)) :
    ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, c < 1 →
      ∃ h ∈ Ioo (0 : ℝ) δ, c < p h := by sorry
