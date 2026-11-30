-- Prove2me | Theorems.hex_c7.hex_8f.Thm_FourBlockIP_Prop12_Q_identity
-- name    : FourBlockIP.Prop12.Q_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:05:46.317522+00:00
-- url     : https://prove2.me/theorems/c78f3576-7aed-59f4-9620-ec7531e449da
-- title:
--   Proposition 12 of KLL: $Q(I+S)=2I$ for $Q=\sum_{i<k}(-S)^i$, $S^k=I$, $k$ odd
-- statement:
--   Let $R$ be a ring, let $k$ be odd, and let $S\in R$ satisfy $S^k=1$. Put
--
--   $$Q=\sum_{i=0}^{k-1}(-S)^i .$$
--
--   Then
--
--   $$Q\,(1+S)=2 .$$
--
--   In the proof of Proposition 12 of Koutecký–Lassota–Ligthart, $R$ is the ring of $k\times k$ matrices, $k=2T+1$, and $S$ is the cyclic permutation matrix, which satisfies $S^k=I$. The identity $Q(I+S)=2I$ shows that $(I+S)^{-1}=\tfrac12Q$. This is the source of the $\tfrac12$-integrality of the polyhedra $P_b$ in the counterexample showing that the dilation $M$ cannot be taken small.
--
--   **Formalization Note** The statement is for an arbitrary (noncommutative) ring, so it applies verbatim to `Matrix (Fin k) (Fin k) ℤ`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 18, proof of Proposition 12: 'Let k = 2T + 1, which is odd. Let S ∈ {0,1}^{k×k} be the permutation matrix given by S_ij = 1 if i ≡ j + 1 (mod k) ... Set Q = Σ_{i=0}^{k−1} (−S)^i ∈ {−1,1}^{k×k} and observe that Q(I + S) = (Σ_{i=0}^{k−1} (−S)^i)(S^0 + S^1) = Σ_{i=0}^{k−1} (−S)^i − Σ_{i=1}^{k} (−S)^i = S^0 + S^k = 2I.'

import Mathlib

namespace FourBlockIP.Prop12

theorem Q_identity {R : Type} [Ring R] (S : R) (k : ℕ) (hk : Odd k) (hS : S ^ k = 1) :
    (∑ i ∈ Finset.range k, (-S) ^ i) * (1 + S) = 2 := by sorry

end FourBlockIP.Prop12
