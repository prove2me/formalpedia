-- Prove2me | Theorems.hex_86.hex_aa.Thm_Cycbp_exists_rE_le_runTime
-- name    : Cycbp.exists_rE_le_runTime
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:45:33.22799+00:00
-- url     : https://prove2.me/theorems/86aa524b-ed77-5363-a888-a3ec63c03f5c
-- title:
--   Lower bound for even $k$: some $n$-vertex graph has $C_k$-running time at least $\lceil\log_{k-1}(2n+k^2-5k)\rceil$
-- statement:
--   Let $r_E(n,k)$ (`rE n k`) be the least $\rho\in\mathbb N$ with $2n+k^2-5k\le (k-1)^\rho$, the argument computed with natural-number (truncated) subtraction; this is $\lceil\log_{k-1}(2n+k^2-5k)\rceil$, the value claimed for $M_{C_k}(n)$ in Theorem 1.2 of the paper when $k$ is even.
--
--   Here the $C_k$-bootstrap process started from a graph $G$ is the sequence $G_0=G$, $G_{i+1}=G_i$ plus every pair $xy$ of distinct vertices joined in $G_i$ by a simple path on exactly $k$ vertices (so that adding $xy$ completes a copy of $C_k$); $G_i$ is the graph after $i$ rounds (`proc k G i`). The running time $\tau_k(G)$ (`runTime k G`) is the least $i$ with $G_i=G_{i+1}$.
--
--   Let $k\ge 4$ be even. Then there is $N\in\mathbb N$ such that for every $n\ge N$ there exists a graph $G$ on the vertex set $\{0,1,\dots,n-1\}$ with
--   $$
--   r_E(n,k)\le \tau_k(G).
--   $$
--
--   This is the lower half of the even case of Theorem 1.2 of Fabian, Morris and Szabó, $M_{C_k}(n)\ge\lceil\log_{k-1}(2n+k^2-5k)\rceil$ for large $n$; the graph is the path with a triangle on $\ell(n,k)+3$ vertices, padded with isolated vertices.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE

namespace Cycbp

theorem exists_rE_le_runTime (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by sorry

end Cycbp
