-- Prove2me | Theorems.hex_80.hex_ba.Thm_RefractedLevy2010_Bridges_rationalEntranceFunctional
-- name    : RefractedLevy2010.Bridges.rationalEntranceFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:15.068655+00:00
-- url     : https://prove2.me/theorems/80ba085c-a2aa-542d-8cd9-5976f7defe43
-- title:
--   A measurable rational-grid entrance functional
-- statement:
--   Right continuity and openness let every genuine hit be approached from above by rational hits. The rational infimum is measurable jointly in state and path.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.rationalEntranceFunctional (A : Set ℝ) (hA : IsOpen A) :
    let T : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
      ⨅ r : ℚ, if p.1 + p.2 ((r : ℝ).toNNReal) ∈ A then
        (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤
    Measurable T ∧
      ∀ x : ℝ, ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        T (x,f) = ⨅ t : ℝ≥0, ⨅ (_ : x+f t ∈ A), (t : ℝ≥0∞)  := by sorry
