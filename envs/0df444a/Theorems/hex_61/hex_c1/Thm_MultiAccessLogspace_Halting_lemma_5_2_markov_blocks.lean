-- Prove2me | Theorems.hex_61.hex_c1.Thm_MultiAccessLogspace_Halting_lemma_5_2_markov_blocks
-- name    : MultiAccessLogspace.Halting.lemma_5_2_markov_blocks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:06.39985+00:00
-- url     : https://prove2.me/theorems/61c1f97e-c6d6-5e45-bf79-7639cd905556
-- title:
--   Markov bound $\Pr[N\ge 20/q]\le 1/20$ for the first success
-- statement:
--   This is the Markov step that completes the randomness analysis in the proof of Lemma 5.2.
--
--   Let $X_0,X_1,\dots$ be independent Boolean random variables with $\Pr[X_i=1]=q>0$, and let $N\in\mathbb N\cup\{\infty\}$ be the index of the first success counted from $1$ (so $N>n$ iff $X_0=\cdots=X_{n-1}=0$). Then
--
--   $$
--   \Pr\Bigl[N\ge \frac{20}{q}\Bigr]\le\frac1{20}.
--   $$
--
--   In the source, $q=\delta^{2t+1}$ and the algorithm visits at most $\mathrm{poly}(n)\cdot N$ random cells. With probability at least $19/20$, it therefore visits at most $\mathrm{poly}(n)\cdot 20\,\delta^{-(2t+1)}=2^{\mathrm{poly}(n)}$ cells. This is the randomness bound in the conclusion of Lemma 5.2.
--
--   **Formalization Note** $N$ is $\mathbb N_\infty$-valued and coerced to $\mathbb R_{\ge0}^\infty$; the constant $20$ is one concrete choice of the Markov threshold.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.2, proof of Lemma 5.2, 'Randomness complexity' (PDF p. 12): "We have E[N] = (1/δ)^{2t+1} = 2^{poly(n)}. Markov's inequality completes the proof."

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MultiAccessLogspace.Halting

theorem lemma_5_2_markov_blocks {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Bool) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (q : ℝ≥0∞) (hq : ∀ i, P {ω | X i ω = true} = q) (hq0 : 0 < q)
    (N : Ω → ℕ∞) (hN : ∀ ω (n : ℕ), (n : ℕ∞) < N ω ↔ ∀ i < n, X i ω = false) :
    P {ω | 20 * q⁻¹ ≤ (N ω : ℝ≥0∞)} ≤ 20⁻¹ := by sorry

end MultiAccessLogspace.Halting
