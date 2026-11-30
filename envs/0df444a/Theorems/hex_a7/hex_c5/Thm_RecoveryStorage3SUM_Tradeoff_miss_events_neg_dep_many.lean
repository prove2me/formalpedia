-- Prove2me | Theorems.hex_a7.hex_c5.Thm_RecoveryStorage3SUM_Tradeoff_miss_events_neg_dep_many
-- name    : RecoveryStorage3SUM.Tradeoff.miss_events_neg_dep_many
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:48:33.060241+00:00
-- url     : https://prove2.me/theorems/a7c554c8-e7ec-531e-938a-ba360d8e0274
-- title:
--   Lemma 4.1: missing $k$ disjoint witness sets $\le$ product of miss probabilities
-- statement:
--   Negative dependence of many miss events in Lemma 4.1 (p.10), in counting form.
--
--   Let $N,m,k$ be natural numbers and $w_0,\dots,w_{k-1}$ natural numbers with $\sum_{i<k}w_i\le N$. Then
--
--   $$\binom{N-\sum_{i<k}w_i}{m}\binom Nm^{k}\ \le\ \binom Nm\prod_{i<k}\binom{N-w_i}{m}.$$
--
--   Consider a uniformly random $m$-element sample of an $N$-element universe and pairwise disjoint witness sets of sizes $w_i$. Dividing by $\binom Nm^{k+1}$, the inequality says that the probability of missing all $k$ witness sets is at most the product of the $k$ individual miss probabilities. In Lemma 4.1 ($N=n$, $m=|R|$), the events that heavy values $c_0,\dots,c_{k-1}$ with pairwise disjoint witness sets all stay unmarked are therefore negatively dependent, with joint probability at most $\prod_i e^{-|R|\mathrm{count}(c_i)/n}$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (c is marked iff R contains one of its witnesses), p.10; negative dependence of k miss events

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Negative dependence of many miss events in Lemma 4.1 (p.10): for pairwise disjoint witness sets
of sizes `w 0, …, w (k-1)` with total size at most `N`,
`C(N - ∑ w_i, m) · C(N, m)^k ≤ C(N, m) · ∏_i C(N - w_i, m)`, i.e. the probability that a random
`m`-sample misses all `k` witness sets is at most the product of the individual miss
probabilities. -/
theorem miss_events_neg_dep_many (N m : ℕ) (w : ℕ → ℕ) (k : ℕ)
    (hN : ∑ i ∈ Finset.range k, w i ≤ N) :
    (N - ∑ i ∈ Finset.range k, w i).choose m * N.choose m ^ k ≤
      N.choose m * ∏ i ∈ Finset.range k, (N - w i).choose m := by sorry

end RecoveryStorage3SUM.Tradeoff
