-- Prove2me | Theorems.hex_a6.hex_bb.Thm_MultiAccessLogspace_Halting_lemma_3_7_conditional_step
-- name    : MultiAccessLogspace.Halting.lemma_3_7_conditional_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:30.406281+00:00
-- url     : https://prove2.me/theorems/a6bb8d7c-00b6-5159-a1d5-7c27bba91dae
-- title:
--   $\Pr[H\ge d+1\mid H\ge d]=\delta$
-- statement:
--   This is the conditional-probability step in the proof of Lemma 3.7 (generating hyperrulers).
--
--   Let $H$ be a nonnegative-integer random variable and $\delta\in(0,1/2]$, and suppose $\Pr[H\ge h]=\delta^h$ for every $h\in\{0,1,\dots,d+1\}$. Then
--
--   $$
--   \Pr[H\ge d+1\mid H\ge d]=\frac{\delta^{d+1}}{\delta^{d}}=\delta .
--   $$
--
--   In the source, this means that among the values of the sequence that are at least $d$, each one independently exceeds $d$ with probability $\delta$. Hence a value larger than $d$ appears before $b-1$ occurrences of $d$ with probability at most $\delta(b-1)$.
--
--   **Formalization Note** The probability measure is arbitrary (only the tail masses are assumed, and no normalization is needed); conditioning is Mathlib's `ProbabilityTheory.cond`, written `P[t | s]`; probabilities are in $\mathbb R_{\ge0}^\infty$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 3.2, proof of Lemma 3.7 (PDF p. 7): "For each j, we have Pr[H_j ≥ d + 1 | H_j ≥ d] = δ^{d+1}/δ^d = δ"

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MultiAccessLogspace.Halting

theorem lemma_3_7_conditional_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℕ)
    (hH : Measurable H) (δ : ℝ≥0∞) (hδ0 : 0 < δ) (hδ : δ ≤ 2⁻¹) (d : ℕ)
    (htail : ∀ h ≤ d + 1, P {ω | h ≤ H ω} = δ ^ h) :
    P[{ω | d + 1 ≤ H ω} | {ω | d ≤ H ω}] = δ := by sorry

end MultiAccessLogspace.Halting
