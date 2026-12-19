-- Prove2me | Theorems.hex_95.hex_93.Thm_InterdepComplexity_WRAM_ntt_prime
-- name    : InterdepComplexity.WRAM.ntt_prime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:47:23.202619+00:00
-- url     : https://prove2.me/theorems/9593a206-1596-553d-9369-e5f7f259bb0f
-- title:
--   NTT primes: $p \equiv 1 \pmod{2^t}$, $p \le K 4^t t^2$, with a root of unity of order $2^t$
-- statement:
--   Word-size primes for the number-theoretic transform.
--
--   There is an absolute constant $K$ with the following property. For every $t\ge1$ there is a prime $p$ with
--
--   $$p\equiv 1 \pmod{2^t},\qquad p\le K\cdot 4^t\cdot t^2,$$
--
--   and there is an element $\omega\in\mathbb Z/p\mathbb Z$ whose multiplicative order is exactly $2^t$.
--
--   Such an $\omega$ is a principal $2^t$-th root of unity in the field $\mathbb F_p$. Hence cyclic convolutions of length $2^t$ over $\mathbb F_p$ can be computed with the radix-2 fast Fourier transform (number-theoretic transform). Because $p$ is only polynomially larger than the transform length, $p$ fits in a constant number of $O(\log N)$-bit machine words. A word RAM can therefore multiply $b$-bit integers in $O(b)$ word operations, by a number-theoretic transform at the base and a constant number of Schönhage levels above it. This is the arithmetic that the $O(N\log N)$ and $O(N)$ bounds of Theorem 1 and Corollary 4.16 rely on, since they compare and output $b$-bit fractions.
--
--   **Formalization Note.** The bound comes from Chowla's estimate under the generalized Riemann hypothesis for Dirichlet $L$-functions. Both are Proved on the platform (`GRH.grh_implies_least_prime_modEq`, `GRH.dirichlet_zero_free_bound`); the estimate is applied with modulus $2^t$ and residue $1$.
-- source:
--   S. Chowla, On the least prime in an arithmetical progression, J. Indian Math. Soc. 1 (1934) (least prime p = a mod q is O(q^2 log^2 q) under GRH); used for word-RAM integer multiplication (e.g. Knuth, TAOCP Vol. 2, Sec. 4.3.3) towards Theorem 1 / Corollary 4.16 of Loiseau, Mauras and Xu, arXiv:2603.18668v1

import Mathlib

namespace InterdepComplexity.WRAM

theorem ntt_prime : ∃ K : ℕ, ∀ t : ℕ, 1 ≤ t →
    ∃ p : ℕ, p.Prime ∧ 2 ^ t ∣ p - 1 ∧ p ≤ K * 4 ^ t * t ^ 2 ∧
      ∃ ω : ZMod p, orderOf ω = 2 ^ t := by sorry

end InterdepComplexity.WRAM
