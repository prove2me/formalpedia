-- Prove2me | Theorems.hex_68.hex_1b.Thm_AndricaConjecture_andrica_record_gap_above_2pow64
-- name    : AndricaConjecture.andrica_record_gap_above_2pow64
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-11-28T19:05:43.346124+00:00
-- url     : https://prove2.me/theorems/681b7016-5313-592d-9a4b-c597328c864b
-- title:
--   Andrica's gap inequality at first-occurrence maximal prime gaps above $2^{64}$
-- statement:
--   Let $p_0 < p_1 < \cdots$ be the primes in zero-based indexing, so $p_0=2$, $p_1=3$, and $p_n=\mathrm{Nat.nth}\,\mathrm{Prime}\,n$. Call an index $n$ a first-occurrence record for the prime gap if every earlier gap is strictly smaller:
--   $$p_{m+1}-p_m < p_{n+1}-p_n \qquad \text{for every } m<n.$$
--   This theorem asserts the gap form of Andrica's conjecture at every record index whose prime is at least $2^{64}$:
--   $$p_{n+1}-p_n < 2\sqrt{p_n}+1.$$
--   It is the open asymptotic tail of `AndricaConjecture.andrica_record_gap`, beyond the range covered by the exhaustive maximal-gap computations. The bound $2^{64}=18\,446\,744\,073\,709\,551\,616$ is the end of the 2018 Prime Gap Search verification; every record above it lies outside every finite maximal-gap table, and the statement is the genuinely open part of the maximal-gap approach to Andrica's conjecture.
--
--   **Formalization Note** The hypothesis bounds the prime $p_n$, not the index $n$. The subtraction is in $\mathbb{N}$ and is harmless because consecutive primes increase.
-- source:
--   Restriction of Andrica's conjecture to first-occurrence maximal prime gaps, in the form used by M. Visser, Variants on Andrica's conjecture with and without the Riemann hypothesis, Mathematics 6 (2018), no. 12, 289, section 6, https://arxiv.org/abs/1804.02500 ; the threshold 2^64 is the range of the exhaustive maximal-gap computation, Prime Gap Search (PGS), Mersenne Forum, 2018, https://primegap-list-project.github.io/fully-analyzed/ .

import Mathlib

namespace AndricaConjecture

theorem andrica_record_gap_above_2pow64 (n : Nat)
    (hn : 2 ^ 64 ≤ Nat.nth Nat.Prime n)
    (hrec : ∀ m : Nat, m < n →
      Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m <
        Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) :
    (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : Real) <
      2 * Real.sqrt (Nat.nth Nat.Prime n : Real) + 1 := by
  sorry

end AndricaConjecture
