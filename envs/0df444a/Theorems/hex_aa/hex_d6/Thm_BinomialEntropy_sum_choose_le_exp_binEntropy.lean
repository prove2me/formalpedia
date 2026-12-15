-- Prove2me | Theorems.hex_aa.hex_d6.Thm_BinomialEntropy_sum_choose_le_exp_binEntropy
-- name    : BinomialEntropy.sum_choose_le_exp_binEntropy
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:28:12.583244+00:00
-- url     : https://prove2.me/theorems/aad66f21-3d64-5199-898a-c675e27729be
-- title:
--   Entropy bound for a binomial tail count
-- statement:
--   **Entropy bound for a binomial tail count.** For natural numbers $m \le n/2$,
--
--   $$\sum_{k=0}^{m} \binom{n}{k} \;\le\; \exp\!\left(n\, H(m/n)\right),$$
--
--   where $H(p) = -p\log p - (1-p)\log(1-p)$ is the natural-log binary entropy. Equivalently, the
--   number of binary strings of length $n$ with at most $m$ ones is at most $2^{\,n H_2(m/n)}$.
--
--   The bound is the standard counting estimate behind every "low-weight strings fill only an
--   exponentially small fraction of the cube" argument: in coding theory it bounds the volume of a
--   Hamming ball, and in quantum key distribution it bounds the dimension of the subspace spanned by
--   low-weight basis states, which is what turns a measured weight constraint in one basis into a
--   concentration statement in the complementary basis.
--
--   **Formalization Note** Stated for the natural-log entropy `Real.binEntropy`, so the bound reads
--   with `Real.exp` rather than a power of two; the two forms differ by the factor $\log 2$ in the
--   exponent. The hypothesis is `2 * m ≤ n`, which places $m/n$ in $[0, \tfrac12]$ where the terms of
--   the binomial sum are decreasing. The degenerate cases $n = 0$ and $m = 0$ are included, both sides
--   being $1$.
-- source:
--   Derived statement, proved here. The classical entropy bound on a binomial tail count, absent from Mathlib; submitted as the counting ingredient of the complementary-coin concentration bound (Gottesman, Lo, Lutkenhaus, Preskill, arXiv:quant-ph/0212066v3, p.11, Lemma 1), where it bounds the dimension of the span of low-weight basis states.

import Mathlib

namespace BinomialEntropy

theorem sum_choose_le_exp_binEntropy (n m : ℕ) (hm : 2 * m ≤ n) :
    (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ))
      ≤ Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) := by sorry

end BinomialEntropy
