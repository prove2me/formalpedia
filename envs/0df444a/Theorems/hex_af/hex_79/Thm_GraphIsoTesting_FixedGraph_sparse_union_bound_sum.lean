-- Prove2me | Theorems.hex_af.hex_79.Thm_GraphIsoTesting_FixedGraph_sparse_union_bound_sum
-- name    : GraphIsoTesting.FixedGraph.sparse_union_bound_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:45:20.125313+00:00
-- url     : https://prove2.me/theorems/af79b467-e1be-5d64-a82c-79518829bc99
-- title:
--   The configuration-model union-bound sum for small row sets is below $1$
-- statement:
--   For $s\ge1$ write $t(s)=\lfloor 3s/2\rfloor$. There are a constant $\delta$ with $0<\delta\le 1/4$ and a threshold $M$ such that for every $m\ge M$
--   $$\sum_{s=1}^{\lfloor\delta m\rfloor}\binom{m}{s}\binom{m}{t(s)}\left(\frac{9\,t(s)}{m}\right)^{3s}<1 .$$
--
--   Each summand bounds the expected number of pairs $(S,T)$, where $S$ is a set of $s$ rows and $T$ a set of $t(s)$ columns, such that all $3s$ half-edges of $S$ land in $T$, in a configuration model whose column classes have size at least $m/9$. The inequality therefore shows that a random sparse configuration has, with positive probability, no small set of rows whose neighbourhood is at most $3/2$ times as large, which gives linear independence of all sets of at most $\delta m$ rows (Lemma 2.3).
-- source:
--   Amit Dror, A Linear Lower Bound on Testing Graph Isomorphism in the Bounded-Degree Model, STOC 2027 submission #130, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/130.pdf, pp. 6-7, proof of Lemma 2.3 (estimate of the union-bound sum over 2 <= s <= delta n)

import Mathlib

namespace GraphIsoTesting.FixedGraph

theorem sparse_union_bound_sum :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∑ s ∈ Finset.Icc 1 ⌊δ * (m : ℝ)⌋₊,
        ((m.choose s : ℝ) * (m.choose (3 * s / 2) : ℝ) *
          (9 * ((3 * s / 2 : ℕ) : ℝ) / (m : ℝ)) ^ (3 * s)) < 1 := by sorry

end GraphIsoTesting.FixedGraph
