-- Prove2me | Theorems.hex_81.hex_25.Thm_RecoveryStorage3SUM_Tradeoff_miss_events_neg_dep
-- name    : RecoveryStorage3SUM.Tradeoff.miss_events_neg_dep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:58.047134+00:00
-- url     : https://prove2.me/theorems/812558be-c02b-578a-b512-919c478ae440
-- title:
--   Lemma 4.1: $\binom{N-w-w'}m\binom Nm\le\binom{N-w}m\binom{N-w'}m$ (miss events negatively dependent)
-- statement:
--   The events that two values stay unmarked in Lemma 4.1 (p.10) are negatively dependent, in counting form.
--
--   Let $N,w,w',m$ be natural numbers with $w+w'\le N$. Then
--
--   $$\binom{N-w-w'}{m}\binom Nm\ \le\ \binom{N-w}{m}\binom{N-w'}{m}.$$
--
--   Consider a uniformly random $m$-element sample of an $N$-element universe, and disjoint witness sets of sizes $w$ and $w'$ for two values $c,c'$. Dividing by $\binom Nm^2$, the inequality says
--
--   $$\Pr[\text{the sample misses both witness sets}]\le\Pr[\text{misses the first}]\cdot\Pr[\text{misses the second}].$$
--
--   In Lemma 4.1 ($N=n$, $m=|R|$), the events "$c$ is unmarked" and "$c'$ is unmarked" for two heavy values with disjoint witness sets are therefore negatively dependent. In particular, the probability that both stay unmarked is at most the product of the individual bounds $e^{-|R|\mathrm{count}(c)/n}\cdot e^{-|R|\mathrm{count}(c')/n}$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (c is marked iff R contains one of its count(c) witnesses), p.10; negative dependence of the miss events for disjoint witness sets

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Negative dependence of the miss events of Lemma 4.1 (p.10): for disjoint witness sets of sizes
`w` and `w'` in a universe of size `N ≥ w + w'`,
`C(N - w - w', m) · C(N, m) ≤ C(N - w, m) · C(N - w', m)`, i.e. the probability that a random
`m`-sample misses both witness sets is at most the product of the two miss probabilities. -/
theorem miss_events_neg_dep (N w w' m : ℕ) (hN : w + w' ≤ N) :
    (N - w - w').choose m * N.choose m ≤ (N - w).choose m * (N - w').choose m := by sorry

end RecoveryStorage3SUM.Tradeoff
