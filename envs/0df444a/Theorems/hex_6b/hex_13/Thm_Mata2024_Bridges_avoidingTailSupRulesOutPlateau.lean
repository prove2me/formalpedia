-- Prove2me | Theorems.hex_6b.hex_13.Thm_Mata2024_Bridges_avoidingTailSupRulesOutPlateau
-- name    : Mata2024.Bridges.avoidingTailSupRulesOutPlateau
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:55:49.949015+00:00
-- url     : https://prove2.me/theorems/6b13c699-6846-50e0-a2e2-72af224c99ba
-- title:
--   AvoidingTailSupRulesOutPlateau
-- statement:
--   A positive maximum plateau would force a fixed-level equality for a positive-measure range of split times.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.avoidingTailSupRulesOutPlateau (S : ℝ≥0→ℝ) (hS : ContinuousWithinAt S (Ici 0) 0)
    (h0 : S 0=0) (a : ℝ) (ha : 0<a)
    (hTail : ∀ r : ℚ, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      S s.toNNReal < a → S (s.toNNReal+(r:ℝ).toNNReal)≠a) :
    ¬ ∃ u v : ℝ≥0,u<v ∧ ∀ t∈Ioo u v,S t=a := by sorry
