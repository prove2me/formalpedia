-- Prove2me | Theorems.hex_ae.hex_6a.Thm_RecoveryStorage3SUM_Tradeoff_clean_union
-- name    : RecoveryStorage3SUM.Tradeoff.clean_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:53.804651+00:00
-- url     : https://prove2.me/theorems/ae6a0b68-0502-5f60-9f64-cd370a45ac2c
-- title:
--   Lemma 4.4: a run is unclean with probability $O(1/\log^2 n)$
-- statement:
--   Union-bound step in the proof of Lemma 4.4 (many clean runs), p.11.
--
--   Fix a target $c$ and a run with random prime $p$. The run is *clean* for $c$ if no marked value $c'\in C^\star$ with $c'\ne c$ satisfies $c'\equiv c\pmod p$. Let $C=C^\star\setminus\{c\}$ and, for $c'\in C$, let $E_{c'}$ be the event $c'\equiv c\pmod p$. Let $n>1$ and $\kappa\ge0$, and suppose
--
--   1. $|C|\le3n^{2-\delta}$ (the size bound $|C^\star|\le|R||B|$);
--   2. $\Pr[E_{c'}]\le\kappa/(n^{2-\delta}\log^2 n)$ for every $c'\in C$ (Lemma 2.2).
--
--   Then the probability that the run is not clean for $c$ satisfies
--
--   $$\Pr\Bigl[\bigcup_{c'\in C}E_{c'}\Bigr]\le\frac{3\kappa}{\log^2 n}.$$
--
--   So each run is clean with probability $1-O(1/\log^2 n)$; a Chernoff bound over the $J$ independent runs then yields at least $J/2$ clean runs.
--
--   **Formalization Note** The probability is `μ.real` on an abstract probability space; the paper's expected-count-plus-Markov argument is replaced by the equivalent union bound.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4, p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory

/-- Proof of Lemma 4.4, p.11: a run is unclean for `c` iff some marked `c' ∈ C⋆ \ {c}` is congruent
to `c` modulo the run's prime. Each such event has probability `O(1/(n^{2-δ} log² n))`
(Lemma 2.2), and `|C⋆| ≤ 3 n^{2-δ}`, so by a union bound the run is unclean with probability
`O(1/log² n)`. -/
theorem clean_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Finset ℤ) (E : ℤ → Set Ω) (n δ κ : ℝ) (hn : 1 < n) (hκ : 0 ≤ κ)
    (hC : (C.card : ℝ) ≤ 3 * n ^ (2 - δ))
    (hE : ∀ c' ∈ C, μ.real (E c') ≤ κ / (n ^ (2 - δ) * Real.log n ^ 2)) :
    μ.real (⋃ c' ∈ C, E c') ≤ 3 * κ / Real.log n ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
