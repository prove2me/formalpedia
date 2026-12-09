-- Prove2me | Theorems.hex_63.hex_88.Thm_Cycbp_block_sum
-- name    : Cycbp.block_sum
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:33:38.012275+00:00
-- url     : https://prove2.me/theorems/6388af7a-b28f-5f14-a564-8cc9efac22ea
-- title:
--   Sums of $(k-1)^{i-2}$ elements of $S_2$ are edges of $P_n^i$
-- statement:
--   Let $k \ge 5$ be odd and $n \ge 2(k-1)$. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices; and $S_2$ (`Cycbp.S2`) is the set of natural numbers $e \ge 1$ for which there are natural numbers $s, p, q$ with $p + q + s = k - 1$ and $e + q = s(k-1) + p$ (equivalently $e = s(k-1) + (p - q)$).
--
--   Let $i \ge 2$ and put $T = (k-1)^{i-2}$. Let $x, y \in \{0, \dots, n-1\}$ and let $e : \mathbb N \to \mathbb N$ be such that $e_j \in S_2$ for every $j < T$ and
--
--   $$
--   x + \sum_{j=0}^{T-1} e_j = y .
--   $$
--
--   Then $xy$ is an edge of $P_n^i$.
--
--   This is one of the two building blocks used to show that every pair allowed by the semigroup condition is joined in round $i$. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem block_sum {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n) (e : ℕ → ℕ), (∀ j, j < (k - 1) ^ (i - 2) → S2 k (e j)) →
      x.val + ∑ j ∈ Finset.range ((k - 1) ^ (i - 2)), e j = y.val → (PP k n i).Adj x y := by sorry

end Cycbp
