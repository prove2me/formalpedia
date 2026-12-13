-- Prove2me | Theorems.hex_b1.hex_c7.Thm_RefractedLevy2010_Bridges_orderedRamp
-- name    : RefractedLevy2010.Bridges.orderedRamp
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:29.075566+00:00
-- url     : https://prove2.me/theorems/b1c70513-b4aa-51c8-ad70-18e8e3384546
-- title:
--   Lipschitz ramps ordered in approximation index as well as reserve
-- statement:
--   Clipped linear ramps increase pointwise to the strict-threshold indicator, and are monotone in the reserve.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Filter
open scoped Topology NNReal

theorem RefractedLevy2010.Bridges.orderedRamp (b : ℝ) :
    ∃ r : ℕ → ℝ → ℝ,
      (∀ n, Continuous (r n)) ∧ (∀ n, Monotone (r n)) ∧ (∀ z, Monotone (fun n => r n z)) ∧
      (∀ n z, 0 ≤ r n z ∧ r n z ≤ 1) ∧
      (∀ n x y, |r n x - r n y| ≤ ((n : ℝ)+1) * |x-y|) ∧
      ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0))  := by sorry
