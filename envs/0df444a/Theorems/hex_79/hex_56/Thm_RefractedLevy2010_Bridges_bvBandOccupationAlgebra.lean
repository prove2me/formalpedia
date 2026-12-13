-- Prove2me | Theorems.hex_79.hex_56.Thm_RefractedLevy2010_Bridges_bvBandOccupationAlgebra
-- name    : RefractedLevy2010.Bridges.bvBandOccupationAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:49.335849+00:00
-- url     : https://prove2.me/theorems/7956c3d3-793f-59b3-84e9-0e03cf1d4e35
-- title:
--   Algebraic elimination in the bounded-variation resolvent equations
-- statement:
--   Evaluate the two recurrences at the threshold; the nonzero shifted scale ratio determines the unknown coefficient.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

theorem RefractedLevy2010.Bridges.bvBandOccupationAlgebra (p k w : ℝ → ℝ) (b a D β R : ℝ) (hβ : β ≠ 0) (hWa : w a ≠ 0)
    (hBelow : ∀ x ≤ b, p x = w x*R-k x)
    (hAboveAtBoundary : p b = β*D-k b + (w b-β*w a)*R)
    (hAbove : ∀ x ≥ b, x ≤ a → ∃ t : ℝ, p x = t*D-k x + (w x-t*w a)*R) :
    R = D/w a ∧ ∀ x ≤ a, p x = w x/w a*D-k x  := by sorry
