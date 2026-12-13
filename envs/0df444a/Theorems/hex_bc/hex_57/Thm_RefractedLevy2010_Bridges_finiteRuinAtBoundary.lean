-- Prove2me | Theorems.hex_bc.hex_57.Thm_RefractedLevy2010_Bridges_finiteRuinAtBoundary
-- name    : RefractedLevy2010.Bridges.finiteRuinAtBoundary
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:38:22.846669+00:00
-- url     : https://prove2.me/theorems/bc577a92-f25d-505f-b0e4-736568015e1c
-- title:
--   Closed boundary at a finite strict downward passage
-- statement:
--   Right continuity prevents a positive value at the finite downward passage. A strictly negative value cannot occur at time zero from a nonnegative initial state.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.finiteRuinAtBoundary {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (h0 : 0 ≤ U 0 ω) (t : ℝ≥0) (hL : lower U 0 ω = (t : ℝ≥0∞)) :
    U t ω ≤ 0 ∧ (U t ω < 0 → 0 < t)  := by sorry
