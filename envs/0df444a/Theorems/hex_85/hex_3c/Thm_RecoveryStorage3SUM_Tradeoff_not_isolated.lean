-- Prove2me | Theorems.hex_85.hex_3c.Thm_RecoveryStorage3SUM_Tradeoff_not_isolated
-- name    : RecoveryStorage3SUM.Tradeoff.not_isolated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:21:07.203958+00:00
-- url     : https://prove2.me/theorems/853c7b32-ee5b-4b79-9321-871c8dd45912
-- title:
--   Lemma 4.7: $a$ is not isolated in a fixed partition w.p. $\le 2/3$
-- statement:
--   Union bound in the proof of Lemma 4.7 (coordinate discovery), p.12.
--
--   Fix a first coordinate $a$ occurring in $M_r$ and a partition into $L$ parts. Let $F$ be the set of the other first coordinates occurring in $M_r$, and for $a'\in F$ let $\mathrm{Same}_{a'}$ be the event that $a'$ lies in $a$'s part. Suppose that
--
--   1. $\Pr[\mathrm{Same}_{a'}]\le2/L$ for every $a'\in F$;
--   2. $|F|\le2n^{\delta}\log^2 n$ (Observation 4.5 and Lemma 4.6);
--   3. $L\ge6n^{\delta}\log^2 n$, with $L>0$.
--
--   Then the probability that $a$ is not isolated in this partition satisfies
--
--   $$\Pr\Bigl[\bigcup_{a'\in F}\mathrm{Same}_{a'}\Bigr]\le\frac23,$$
--
--   so $a$ is isolated with probability at least $1/3$. Since the $K$ partitions are independent, $a$ is isolated in some partition with high probability.
--
--   **Formalization Note** The probability is `μ.real`; the events are arbitrary subsets of the probability space.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7 (union bound over other first coordinates), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory

/-- Proof of Lemma 4.7, p.12: a fixed other first coordinate `a'` lies in `a`'s part with
probability at most `2/L`; with at most `2 n^δ log² n` other first coordinates and
`L ≥ 6 n^δ log² n`, the union bound shows that `a` is not isolated in a fixed partition with
probability at most `2/3`. -/
theorem not_isolated {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset ℤ) (Same : ℤ → Set Ω) (n δ L : ℝ) (hL0 : 0 < L)
    (hF : (F.card : ℝ) ≤ 2 * n ^ δ * Real.log n ^ 2) (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L)
    (hS : ∀ a' ∈ F, μ.real (Same a') ≤ 2 / L) :
    μ.real (⋃ a' ∈ F, Same a') ≤ 2 / 3 := by sorry

end RecoveryStorage3SUM.Tradeoff
