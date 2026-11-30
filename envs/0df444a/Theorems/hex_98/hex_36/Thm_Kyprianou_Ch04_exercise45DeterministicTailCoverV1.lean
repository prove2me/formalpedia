-- Prove2me | Theorems.hex_98.hex_36.Thm_Kyprianou_Ch04_exercise45DeterministicTailCoverV1
-- name    : Kyprianou.Ch04.exercise45DeterministicTailCoverV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:16:28.12229+00:00
-- url     : https://prove2.me/theorems/98364e5e-7e91-48cb-b2b4-893293d3f3f6
-- title:
--   Separate right continuity transfers a tail oscillation to countable grids
-- statement:
--   Use the triangle inequality to select one cutoff relative to the upper cutoff. Approximate it from the right and then approximate physical time from the right, losing at most a quarter of the original tolerance.
-- source:
--   Kyprianou (2006), Exercise 4.5 proof auxiliary

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45DeterministicTailCoverV1
    (A : ℝ → NNReal → ℝ) (b δ : ℝ) (T : NNReal) (hδ : 0 < δ)
    (r : ℕ → ℝ) (s : ℕ → NNReal)
    (hr : ∀ a : ℝ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε →
      ∃ i, a ≤ r i ∧ dist (r i) a < ε)
    (hs : ∀ t ≤ T, ∀ ε : ℝ, 0 < ε →
      ∃ j, t ≤ s j ∧ dist (s j) t < ε)
    (hc : ∀ a : ℝ, 0 < a → a < b → ∀ t ≤ T,
      ContinuousWithinAt (fun e => A e t) (Ici a) a)
    (ht : ∀ i t, t ≤ T →
      ContinuousWithinAt (fun u => A (r i) u - A b u) (Ici t) t) :
    (∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
      ∃ t ≤ T, δ ≤ |A a t-A q t|) →
      ∃ i j : ℕ, δ/4 ≤ |A (r i) (s j)-A b (s j)| := by sorry
