-- Prove2me | Theorems.hex_b4.hex_39.Thm_Cycbp_adj_skip
-- name    : Cycbp.adj_skip
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:50:31.895838+00:00
-- url     : https://prove2.me/theorems/b4399662-a943-510c-9a85-6d886a2201b4
-- title:
--   The ends of a path with $(k-1)^i$ edges are adjacent after $i$ rounds of the $C_k$-process
-- statement:
--   Let $k\ge 3$ and $i\in\mathbb N$, let $G$ be a simple graph on a vertex type $V$, let $u:\mathbb N\to V$ (written $u_p=u(p)$) and $p\in\mathbb N$. For $j\in\mathbb N$ write $G_j$ for the graph after $j$ rounds of the $C_k$-bootstrap process started at $G$ (`Cycbp.proc k G j`): $G_0=G$, and $G_{j+1}$ consists of the edges of $G_j$ together with every pair $xy$, $x\neq y$, such that $G_j$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ completes a copy of $C_k$). Assume
--
--   1. $u_{p+t}u_{p+t+1}$ is an edge of $G$ for every $t<(k-1)^i$;
--   2. the vertices $u_p,u_{p+1},\dots,u_{p+(k-1)^i}$ are pairwise distinct (if $s,t\le (k-1)^i$ and $u_{p+s}=u_{p+t}$, then $s=t$).
--
--   Then
--
--   $$u_p\,u_{p+(k-1)^i}\in E(G_i).$$
--
--   **Role.** This is the form of the "distance $(k-1)^{i}$" argument that is actually needed in the even-case upper bound for non-bipartite graphs (the ends of a sub-path with $(k-1)^i$ edges, which need not be a shortest path, are adjacent at round $i$). It is used for the edges along the arms of a fold walk in the mid-edge and long-walk steps of the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

universe u

theorem adj_skip {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (i : ℕ) {u : ℕ → V} {p : ℕ}
    (hadj : ∀ t, t < (k - 1) ^ i → G.Adj (u (p + t)) (u (p + t + 1)))
    (hinj : ∀ s t, s ≤ (k - 1) ^ i → t ≤ (k - 1) ^ i → u (p + s) = u (p + t) → s = t) :
    (proc k G i).Adj (u p) (u (p + (k - 1) ^ i)) := by sorry

end Cycbp
