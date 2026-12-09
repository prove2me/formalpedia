-- Prove2me | Theorems.hex_76.hex_7a.Thm_Cycbp_FoldWalk_card_arms
-- name    : Cycbp.FoldWalk.card_arms
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:50:19.931281+00:00
-- url     : https://prove2.me/theorems/767a1534-e6da-5485-acfd-d8bb0c7ba768
-- title:
--   The two arms of a fold walk fit into the vertex set
-- statement:
--   Let $G$ be a simple graph on a finite vertex set $V$, and let $L,c\in\mathbb N$. Let $u$ be a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$. Assume
--
--   1. $c<L\le 2c+1$;
--   2. $L\ge 3$;
--   3. $u_0\neq u_L$.
--
--   Then
--
--   $$c+2\le |V| \qquad\text{and}\qquad L-c+2\le |V|.$$
--
--   With $\ell=c$ and $\ell'=L-1-c$ the lengths of the two arms of the walk, this says $\ell\le |V|-2$ and $\ell'\le |V|-3$.
--
--   **Role.** In the even-case upper bound of Theorem 1.2 of Fabian, Morris and Szabó for non-bipartite graphs on at most $n$ vertices, these bounds on the arm lengths are combined with $2n+k^2-5k\le (k-1)^{r}$ to verify the arm hypotheses of the long-walk case.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Mathlib.Data.Fintype.Card

namespace Cycbp

universe u

theorem FoldWalk.card_arms {V : Type u} [Fintype V] {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ}
    (h : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (h3 : 3 ≤ L) (hne : u 0 ≠ u L) :
    c + 2 ≤ Fintype.card V ∧ L - c + 2 ≤ Fintype.card V := by sorry

end Cycbp
