-- Prove2me | Theorems.hex_b4.hex_17.Thm_RefractedLevy2010_Bridges_upperPassageAtLevel
-- name    : RefractedLevy2010.Bridges.upperPassageAtLevel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:45:19.517252+00:00
-- url     : https://prove2.me/theorems/b41754ef-888e-5de9-84e9-03ec469b4245
-- title:
--   First strict upper passage reaches the level continuously
-- statement:
--   Right continuity gives a value at least the upper boundary, and the absence of upward jumps rules out overshoot.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.upperPassageAtLevel {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (hJ : ∀ t l, 0 < t → Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l) → U t ω ≤ l)
    (a : ℝ) (ha : U 0 ω ≤ a) (t : ℝ≥0) (ht : upper U a ω = (t : ℝ≥0∞)) :
    U t ω = a  := by sorry
