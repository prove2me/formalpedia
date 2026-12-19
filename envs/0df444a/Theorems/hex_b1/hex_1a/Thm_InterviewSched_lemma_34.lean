-- Prove2me | Theorems.hex_b1.hex_1a.Thm_InterviewSched_lemma_34
-- name    : InterviewSched.lemma_34
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:45.406617+00:00
-- url     : https://prove2.me/theorems/b11a1944-318e-564d-8d18-85c2b2345223
-- title:
--   Lemma 34 — Independent indicators X₁..X_q, X = ΣXᵢ, M = E[X]: for 0 ≤ s ≤ M, P(X > s) ≥ 1 − exp((2s − M)/2).
-- statement:
--   Lemma 34 (arXiv:2602.20358v2, p. 32). For a positive integer `q`, let `X₁, …, X_q` be independent indicator random variables and `X = Σ Xᵢ`, `M = E[X]`. Then for every `0 ≤ s ≤ M`, `Pr(X > s) ≥ 1 − exp((−M + 2s)/2)`.
--
--   Differences from the source:
--   - encoding: "independent indicator random variables" → measurable X_i, mutually independent (iIndepFun), each a.s. 0 or 1; reason: indicators of events; the means may differ
-- source:
--   arXiv:2602.20358v2, Lemma 34, p. 32 (PDF 32)

import Mathlib

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 34 (p. 32). For a positive integer `q`, let `X₁, …, X_q` be independent indicator random
variables and `X = Σ Xᵢ`, `M = E[X]`. Then for every `0 ≤ s ≤ M`,
`Pr(X > s) ≥ 1 − exp((−M + 2s)/2)`. -/
theorem lemma_34 {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (q : ℕ) (hq : 0 < q) (X : Fin q → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (s : ℝ) (hs : 0 ≤ s)
    (hsM : s ≤ ∫ ω, (∑ i, X i ω) ∂P) :
    1 - Real.exp ((-(∫ ω, (∑ i, X i ω) ∂P) + 2 * s) / 2) ≤
      (P {ω | s < ∑ i, X i ω}).toReal := by sorry

end InterviewSched
