-- Prove2me | Theorems.hex_c0.hex_cf.Thm_RefractedLevy2010_Bridges_compactProbabilityDiagonal
-- name    : RefractedLevy2010.Bridges.compactProbabilityDiagonal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:47.737791+00:00
-- url     : https://prove2.me/theorems/c0cf0e54-fd85-5273-90b6-cd285225e3a8
-- title:
--   Compact convergence in probability yields an almost-sure diagonal subsequence
-- statement:
--   Choose one increasing index per growing time horizon with a summable probability of exceeding a shrinking tolerance, and apply Borel-Cantelli.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.compactProbabilityDiagonal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℕ → ℕ → Ω → ℝ≥0∞)
    (hm : ∀ n ω, Monotone (fun k => R n k ω))
    (hProb : ∀ k : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n => P {ω | ε < R n k ω}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto (fun n => R (φ n) k ω) atTop (𝓝 0)  := by sorry
