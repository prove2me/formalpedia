-- Prove2me | Theorems.hex_66.hex_c3.Thm_Cycbp_FoldWalk_midedge
-- name    : Cycbp.FoldWalk.midedge
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:51:11.689829+00:00
-- url     : https://prove2.me/theorems/66c33ce0-8a5f-5a50-8e8f-8e399515f816
-- title:
--   Mid-edges of a fold walk: $u_{c-h}u_{c+h+k-1}$ and $u_{c-h-(k-1)}u_{c+h}$ lie in $G_i$
-- statement:
--   Let $k\ge 4$ be even. Let $G$ be a simple graph on a vertex type $V$, and $L,c\in\mathbb N$. Let $u$ be a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$. For $j\in\mathbb N$ write $G_j$ for the graph after $j$ rounds of the $C_k$-bootstrap process started at $G$ (`Cycbp.proc k G j`): $G_0=G$, and $G_{j+1}$ consists of the edges of $G_j$ together with every pair $xy$, $x\neq y$, such that $G_j$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ completes a copy of $C_k$). Let $i\ge 1$ and let $h\in\mathbb N$ satisfy $2h+(k-1)=(k-1)^i$. Then:
--
--   1. (A) if $h\le c$ and $c+h+(k-1)\le L$, then $u_{c-h}\,u_{c+h+k-1}\in E(G_i)$;
--   2. (B) if $h+(k-1)\le c$ and $c+h\le L$, then $u_{c-h-(k-1)}\,u_{c+h}\in E(G_i)$.
--
--   In the paper's notation $v_j=u_{c-j}$, $w_j=u_{c+1+j}$, these are the pairs $v_h w_{h+k-2}$ and $v_{h+k-1}w_{h-1}$ (with $w_{-1}=u_c=v_0$).
--
--   **Role.** These mid-edges provide the edge crossing between the two arms of the fold walk in the long-walk case of the even-case upper bound for non-bipartite graphs. The statement plays the role of Claim 6.10 of the paper in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

namespace MidEdgeAux

variable {V : Type u} {G : SimpleGraph V} {k : ℕ} {u : ℕ → V} {L c : ℕ}

end MidEdgeAux

open MidEdgeAux in
theorem FoldWalk.midedge {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {i h : ℕ} (hi : 1 ≤ i)
    (hh : 2 * h + (k - 1) = (k - 1) ^ i) :
    (h ≤ c → c + h + (k - 1) ≤ L → (proc k G i).Adj (u (c - h)) (u (c + h + (k - 1)))) ∧
    (h + (k - 1) ≤ c → c + h ≤ L → (proc k G i).Adj (u (c - h - (k - 1))) (u (c + h))) := by sorry

end Cycbp
