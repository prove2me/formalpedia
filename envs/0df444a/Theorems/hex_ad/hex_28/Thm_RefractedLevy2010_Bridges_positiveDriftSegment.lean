-- Prove2me | Theorems.hex_ad.hex_28.Thm_RefractedLevy2010_Bridges_positiveDriftSegment
-- name    : RefractedLevy2010.Bridges.positiveDriftSegment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:50:39.370519+00:00
-- url     : https://prove2.me/theorems/ad28752c-2d8f-52bf-8edc-4d15a1256c3e
-- title:
--   Explicit refracted trajectory between jumps
-- statement:
--   For constant raw drift exceeding the payout rate, the path crosses the threshold at a computable time and then continues with the reduced drift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set

theorem RefractedLevy2010.Bridges.positiveDriftSegment (d δ b x : ℝ) (hδ : 0 < δ) (hd : δ < d) :
    let L := max 0 ((b-x)/d)
    let v : ℝ → ℝ := fun t => x+d*t-δ*max 0 (t-L)
    (∀ t ≥ 0, v t = x+d*t - δ *
      ∫ s in (0 : ℝ)..t, if b < v s then (1 : ℝ) else 0) ∧
    (∀ t > 0, b < v t ↔ L < t) ∧
    Continuous v  := by sorry
