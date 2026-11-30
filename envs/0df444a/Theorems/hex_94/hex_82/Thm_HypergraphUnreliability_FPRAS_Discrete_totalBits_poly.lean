-- Prove2me | Theorems.hex_94.hex_82.Thm_HypergraphUnreliability_FPRAS_Discrete_totalBits_poly
-- name    : HypergraphUnreliability.FPRAS.Discrete.totalBits_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:32.174566+00:00
-- url     : https://prove2.me/theorems/94821355-e0b7-57f5-9637-889b29c8a6da
-- title:
--   The discrete sampler uses polynomially many random bits
-- statement:
--   There is a polynomial $P$ such that for every valid input $x$ of Theorem 1.1 the total number of random bits of the discrete protected-pair sampler satisfies
--   $$r\,S\,n^2\cdot 2mL\,Q\ \le\ P(s),$$
--   where $s$ is the resource size: the encoding length plus $\lceil\varepsilon^{-1}\rceil$ plus $1+\lceil\log_2(1/\delta)\rceil$.
--
--   Here $n$ is the number of vertices and $m$ the number of edges, both at most the encoding length, and $\beta=\sum_e(b_e+2)$ is also at most linear in it. $L=n\beta+n$, and $Q$ is the binary length of $64Lm\lceil\varepsilon^{-1}\rceil$. Further, $S=512\binom n2\lceil\varepsilon^{-1}\rceil^2+1$ and $r=2b_\delta+1$, where $b_\delta$ is the binary length of the denominator of $\delta$. This bounds the random bits of Theorem 1.1 for this algorithm.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2): polynomial number of random bits, here for the discrete sampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

namespace HypergraphUnreliability.FPRAS

theorem Discrete.totalBits_poly :
    ∃ P : Polynomial ℕ, ∀ x : RawInstance, x.Valid → Discrete.totalBits x ≤ P.eval x.resourceSize := by sorry

end HypergraphUnreliability.FPRAS
