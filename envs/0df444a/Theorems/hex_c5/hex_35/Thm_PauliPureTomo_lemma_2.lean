-- Prove2me | Theorems.hex_c5.hex_35.Thm_PauliPureTomo_lemma_2
-- name    : PauliPureTomo.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:51.539433+00:00
-- url     : https://prove2.me/theorems/c5356cf0-2d9f-5263-86dd-b7f2a45118b8
-- title:
--   Lemma 2 — Hoeffding for $[-1,1]$ random variables
-- statement:
--   Let $Y_1,\dots,Y_n$ be independent random variables with $\mathbb E[Y_i]=\mu_i$ and $Y_i\in[-1,1]$ almost surely, and $S:=\sum_{i=1}^n(Y_i-\mu_i)$. Then for every $\gamma\ge1$,
--   $$\Pr\big[|S|>\gamma\sqrt n\big]\le2\exp(-\gamma^2/8).$$
--
--   Differences from the source:
--   - encoding: independent random variables with values in an interval almost surely → measurable real functions on a probability space, `iIndepFun`, almost-sure bounds; the means are Lebesgue integrals; reason: Lean’s measure-theoretic form of the same objects; bounded measurable functions are integrable, so no integral is a junk value
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 2, p. 6

import Mathlib


set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo

/-- Lemma 2 (Hoeffding for `[−1,1]` random variables), arXiv:2601.04444v2, p. 6. -/
theorem lemma_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Y : Fin n → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hbd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1) (γ : ℝ) (hγ : 1 ≤ γ) :
    μ {ω | γ * Real.sqrt n < |∑ i, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-γ ^ 2 / 8)) := by sorry

end PauliPureTomo
