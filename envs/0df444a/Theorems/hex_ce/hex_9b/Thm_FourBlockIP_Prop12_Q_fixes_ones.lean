-- Prove2me | Theorems.hex_ce.hex_9b.Thm_FourBlockIP_Prop12_Q_fixes_ones
-- name    : FourBlockIP.Prop12.Q_fixes_ones
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:18:28.154602+00:00
-- url     : https://prove2.me/theorems/ce9bb0f4-4a0b-5dd7-a88b-5ddffbc0a6fc
-- title:
--   Proposition 12 of KLL: $Q\mathbf 1=\mathbf 1$ for $Q=\sum_{i<k}(-S)^i$, $k$ odd
-- statement:
--   Let $R$ be a ring acting on a module $V$, let $S\in R$ and $v\in V$ with $Sv=v$, and let $k$ be odd. Then
--
--   $$Q\,v=v,\qquad Q=\sum_{i=0}^{k-1}(-S)^i .$$
--
--   In the proof of Proposition 12 of Koutecký–Lassota–Ligthart, $S$ is the $k\times k$ cyclic permutation matrix and $v=\mathbf 1$ is the all-ones vector, so $S\mathbf 1=\mathbf 1$ and hence $Q\mathbf 1=\mathbf 1$. This makes $(x^*,u^*)=(\mathbf 1,\mathbf 1)$ satisfy the block constraints $Qx-u=0$, so the point $(x^*,u^*,s^*)$ lies in the dilated polyhedron that witnesses the failure of the IDP.
--
--   **Formalization Note** The statement is for an arbitrary ring acting on a module, so it applies to $k\times k$ integer matrices acting on $\mathbb Z^k$ via `Matrix.mulVec`-style actions or `Module.End`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 19, proof of Proposition 12: 'The integral point (x*, u*, s*) given by x* = 1 ∈ Z^k, u* = 1 ∈ Z^k, and s* = (0, k·M − k), is in the dilated polyhedron k·M·P_b since Q1 = 1.' Here Q = Σ_{i=0}^{k−1} (−S)^i with S the cyclic permutation matrix and k = 2T + 1 odd.

import Mathlib

namespace FourBlockIP.Prop12

theorem Q_fixes_ones {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (S : R) (v : V)
    (hS : S • v = v) (k : ℕ) (hk : Odd k) :
    (∑ i ∈ Finset.range k, (-S) ^ i) • v = v := by sorry

end FourBlockIP.Prop12
