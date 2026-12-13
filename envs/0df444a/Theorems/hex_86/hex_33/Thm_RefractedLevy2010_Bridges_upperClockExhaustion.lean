-- Prove2me | Theorems.hex_86.hex_33.Thm_RefractedLevy2010_Bridges_upperClockExhaustion
-- name    : RefractedLevy2010.Bridges.upperClockExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:15:20.752057+00:00
-- url     : https://prove2.me/theorems/8633abac-cf6d-5911-962a-f9ec8a7b52e2
-- title:
--   Increasing upper boundaries exhaust the finite-time path
-- statement:
--   Every compact path segment is bounded, so its strict upper clock eventually exceeds that segment.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.upperClockExhaustion {Ω : Type*} (U : ℝ≥0 → Ω → ℝ)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ ω t, 0 < t → ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (an : ℕ → ℝ) (hA : Monotone an) (hInf : Tendsto an atTop atTop)
    (L : Ω → ℝ≥0∞) :
    Monotone (fun n ω => min (L ω) (upper U (an n) ω)) ∧
    ∀ ω, (⨆ n, min (L ω) (upper U (an n) ω)) = L ω  := by sorry
