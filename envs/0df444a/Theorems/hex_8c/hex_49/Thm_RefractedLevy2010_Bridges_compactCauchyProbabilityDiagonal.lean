-- Prove2me | Theorems.hex_8c.hex_49.Thm_RefractedLevy2010_Bridges_compactCauchyProbabilityDiagonal
-- name    : RefractedLevy2010.Bridges.compactCauchyProbabilityDiagonal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:00:02.819458+00:00
-- url     : https://prove2.me/theorems/8c4965e9-ab8b-5547-8cab-e82105a590a3
-- title:
--   A compact Cauchy sequence in probability has an almost-sure uniform subsequence
-- statement:
--   A compact Cauchy sequence in probability has an almost-sure uniform subsequence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.compactCauchyProbabilityDiagonal {Ω A : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    (F : ℕ → Ω → A → E) (S : A → ℕ)
    (hProb : ∀ k : ℕ, ∀ e p : ℝ, 0<e → 0<p →
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        P {ω | ∃ x, S x ≤ k ∧ e < dist (F n ω x) (F m ω x)} ≤ ENNReal.ofReal p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∃ f : A → E, (∀ x,Tendsto (fun n => F (φ n) ω x) atTop (𝓝 (f x))) ∧
        ∀ k : ℕ,TendstoUniformlyOn (fun n => F (φ n) ω) f atTop {x | S x ≤ k}  := by sorry
