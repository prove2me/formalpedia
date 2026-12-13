-- Prove2me | Theorems.hex_50.hex_80.Thm_RefractedLevy2010_Bridges_positiveDriftNoLevelOccupation
-- name    : RefractedLevy2010.Bridges.positiveDriftNoLevelOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:32.124403+00:00
-- url     : https://prove2.me/theorems/50801767-d9b2-5d9b-9291-88415fcfaca3
-- title:
--   Positive driver derivative larger than feedback rate rules out level occupation
-- statement:
--   At points of derivative larger than the feedback cap, another hit of the same level cannot occur immediately to the right. Such isolated points are countable.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter MeasureTheory
open scoped Topology

theorem RefractedLevy2010.Bridges.positiveDriftNoLevelOccupation (F C : ℝ → ℝ) (d δ a : ℝ) (hd : δ < d)
    (hC : ∀ t s : ℝ, 0 ≤ t → t ≤ s → C s-C t ≤ δ*(s-t))
    (hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt F d t) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t - C t ≠ a  := by sorry
