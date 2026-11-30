-- Prove2me | Theorems.hex_7a.hex_52.Thm_RecoveryStorage3SUM_Tradeoff_discovery_union
-- name    : RecoveryStorage3SUM.Tradeoff.discovery_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:57.925451+00:00
-- url     : https://prove2.me/theorems/7a526d4c-a534-4b70-b0ee-8b69625b0665
-- title:
--   Lemma 4.7: some coordinate never isolated w.p. $\le n(2/3)^K$
-- statement:
--   Final union bound in the proof of Lemma 4.7 (coordinate discovery), p.12.
--
--   Let $F$ be the set of first coordinates occurring in $M_r$, with $|F|\le n$. For $a\in F$ and a partition $k\in[K]$, let $\mathrm{NotIso}_{a,k}$ be the event that $a$ is not isolated in partition $k$. Suppose that
--
--   1. for each $a\in F$ the events $\mathrm{NotIso}_{a,1},\dots,\mathrm{NotIso}_{a,K}$ are measurable and mutually independent (the $K$ partitions are drawn independently);
--   2. $\Pr[\mathrm{NotIso}_{a,k}]\le2/3$ for all $a\in F$ and $k$ (isolation probability at least $1/3$).
--
--   Then the probability that some first coordinate is isolated in no partition, and hence may fail to enter $\widehat A$, satisfies
--
--   $$\Pr\Bigl[\bigcup_{a\in F}\bigcap_{k\in[K]}\mathrm{NotIso}_{a,k}\Bigr]\le n\Bigl(\frac23\Bigr)^{K}.$$
--
--   With $K=\Theta(\log n)$ this is polynomially small, so with high probability every first coordinate occurring in $M_r$ enters $\widehat A$.
--
--   **Formalization Note** Independence over the partitions is `iIndepSet` for each fixed coordinate; independence across different coordinates is not needed.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7 (independent partitions and union bound over first coordinates), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory ProbabilityTheory

/-- Proof of Lemma 4.7, p.12: for each of the at most `n` first coordinates `a` of `M_r`, the
events "`a` is not isolated in partition `k`" are independent over the `K` partitions and each has
probability at most `2/3`; by a union bound, some first coordinate is isolated in no partition
with probability at most `n (2/3)^K`. -/
theorem discovery_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Fc : Finset ℤ) (K : ℕ) (NotIso : ℤ → Fin K → Set Ω)
    (hmeas : ∀ a k, MeasurableSet (NotIso a k)) (hind : ∀ a ∈ Fc, iIndepSet (NotIso a) μ)
    (hp : ∀ a ∈ Fc, ∀ k, μ.real (NotIso a k) ≤ 2 / 3) (n : ℝ) (hF : (Fc.card : ℝ) ≤ n) :
    μ.real (⋃ a ∈ Fc, ⋂ k, NotIso a k) ≤ n * (2 / 3) ^ K := by sorry

end RecoveryStorage3SUM.Tradeoff
