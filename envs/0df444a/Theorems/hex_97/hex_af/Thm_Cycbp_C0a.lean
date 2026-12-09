-- Prove2me | Theorems.hex_97.hex_af.Thm_Cycbp_C0a
-- name    : Cycbp.C0a
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:35:31.302742+00:00
-- url     : https://prove2.me/theorems/97af9747-c2dc-51b6-9c55-00c8ba3effd1
-- title:
--   On exactly $k$ vertices, the two neighbours of a degree-2 vertex do not become adjacent in one round
-- statement:
--   Let $V$ be a finite set with exactly $k\ge4$ elements and $G$ a graph on $V$. Let $v,a,b\in V$ be such that $va$ and $vb$ are edges of $G$, every neighbour of $v$ is $a$ or $b$, and $ab$ is not an edge of $G$. Let $G_1$ be the graph after one round of the $C_k$-bootstrap process (it adds every pair $xy$, $x\neq y$, joined in $G$ by a path on exactly $k$ vertices). Then
--
--   $$ab\notin E(G_1).$$
--
--   It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem C0a [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (hV : Fintype.card V = k)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hab : ¬ G.Adj a b) : ¬ (step k G).Adj a b := by sorry

end Cycbp
