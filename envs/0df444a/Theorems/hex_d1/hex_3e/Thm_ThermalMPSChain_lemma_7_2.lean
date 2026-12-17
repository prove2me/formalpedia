-- Prove2me | Theorems.hex_d1.hex_3e.Thm_ThermalMPSChain_lemma_7_2
-- name    : ThermalMPSChain.lemma_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:10.118735+00:00
-- url     : https://prove2.me/theorems/d13ebb3f-e428-531f-b88e-8b3da0b50427
-- title:
--   Lemma 7.2 — coarse graining: P^(K)_{t,(K−1)ℓ−j} ≤ (K−1)^{t−1} P^(2)_{t,ℓ}
-- statement:
--   For every $K\ge2$, every $j\in\{0,1,\dots,K-2\}$ and all $t,\ell$,
--   $$P^{(K)}_{t,(K-1)\ell-j}\le(K-1)^{t-1}P^{(2)}_{t,\ell},$$
--   where $P^{(K)}$ is counted on the $n$-vertex line and $P^{(2)}$ on the coarse-grained line of $\lceil n/(K-1)\rceil$ vertices (the blocks of $K-1$ consecutive sites).
--
--   Differences from the source:
--   - reading: P^(2)_{t,ℓ} (line not specified) → P^(2) counted on the coarse-grained line of ⌈n/(K−1)⌉ vertices; reason: the proof's coarse graining {B_1, …, B_{n/(K−1)}}; the count with union [ℓ] does not depend on the line length once ℓ ≤ length
--   - encoding: (K−1)ℓ − j for ℓ with (K−1)ℓ ≥ j → natural-number subtraction; t and ℓ unrestricted; reason: for (K−1)ℓ < j the index truncates to 0 and P_{t,0} = 0, and for t = 0 both counts are 0, so the added instances are trivially true
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 7.2, p. 18 (PDF p. 20)

import Mathlib
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 7.2 (Coarse graining in K).** arXiv:2602.13386v2, Lemma 7.2, p. 18.

For every `K ≥ 2`, every `j ∈ {0, 1, …, K - 2}` and all `t, ℓ`,
`P^{(K)}_{t,(K-1)ℓ-j} ≤ (K - 1)^{t-1} P^{(2)}_{t,ℓ}`, where `P^{(K)}` is counted on the `n`-vertex
line and `P^{(2)}` on the coarse-grained line of `⌈n/(K-1)⌉` vertices (the blocks
`B_s = {(s-1)(K-1)+1, …, s(K-1)}` of the proof).

**Formalization Note.** `⌈n/(K-1)⌉` is `(n + K - 2) / (K - 1)`. -/
theorem lemma_7_2 (n K : ℕ) (hK : 2 ≤ K) (j : ℕ) (hj : j ≤ K - 2) (t ℓ : ℕ) :
    growthCount K n t ((K - 1) * ℓ - j) ≤
      (K - 1) ^ (t - 1) * growthCount 2 ((n + K - 2) / (K - 1)) t ℓ := by sorry

end ThermalMPSChain
