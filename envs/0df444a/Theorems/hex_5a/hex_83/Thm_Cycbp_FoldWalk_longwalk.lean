-- Prove2me | Theorems.hex_5a.hex_83.Thm_Cycbp_FoldWalk_longwalk
-- name    : Cycbp.FoldWalk.longwalk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:51:45.434821+00:00
-- url     : https://prove2.me/theorems/5a8344bc-c9cb-5f50-badb-2c2821a96a98
-- title:
--   Long odd fold walks: the ends are adjacent at round $i$ when $(k-1)^i<L+k^3$ and the arms are short
-- statement:
--   Let $k\ge 4$ be even. Let $G$ be a simple graph on a vertex type $V$, and $L,c\in\mathbb N$. Let $u$ be a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$. For $j\in\mathbb N$ write $G_j$ for the graph after $j$ rounds of the $C_k$-bootstrap process started at $G$ (`Cycbp.proc k G j`): $G_0=G$, and $G_{j+1}$ consists of the edges of $G_j$ together with every pair $xy$, $x\neq y$, such that $G_j$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ completes a copy of $C_k$). Let $i\in\mathbb N$ and assume
--
--   1. $L$ is odd and $c<L\le 2c+1$;
--   2. $u_0\neq u_L$;
--   3. $2k^3\le (k-1)^{i-1}$;
--   4. $(k-1)^i<L+k^3$;
--   5. $2(c+2)+k^2-5k\le (k-1)^i$ and $2(L-c+2)+k^2-5k\le (k-1)^i$ (as integers).
--
--   Then
--
--   $$u_0\,u_L\in E(G_i).$$
--
--   **Role.** This is the long-walk case of the even-case upper bound of Theorem 1.2 of Fabian, Morris and Szabó for connected non-bipartite graphs. In the application the arm hypotheses (5) come from the arm-length bounds $c\le n-2$, $L-1-c\le n-3$ together with $2n+k^2-5k\le (k-1)^i$. It plays the role of Claim 6.11 of the paper in the Lean proof, with the largeness of $i$ made explicit as $2k^3\le (k-1)^{i-1}$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

theorem FoldWalk.longwalk {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) {i : ℕ} (hi : 2 * k ^ 3 ≤ (k - 1) ^ (i - 1)) (hlong : (k - 1) ^ i < L + k ^ 3)
    (harm : 2 * ((c : ℤ) + 2) + (k : ℤ) ^ 2 - 5 * k ≤ ((k : ℤ) - 1) ^ i)
    (harm' : 2 * ((L : ℤ) - c + 2) + (k : ℤ) ^ 2 - 5 * k ≤ ((k : ℤ) - 1) ^ i) :
    (proc k G i).Adj (u 0) (u L) := by sorry

end Cycbp
