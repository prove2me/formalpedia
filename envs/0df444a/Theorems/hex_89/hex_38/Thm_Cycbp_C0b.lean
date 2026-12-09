-- Prove2me | Theorems.hex_89.hex_38.Thm_Cycbp_C0b
-- name    : Cycbp.C0b
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:35:43.295818+00:00
-- url     : https://prove2.me/theorems/893876f3-b680-504f-8784-3c4c96a059bc
-- title:
--   On exactly $k$ vertices, a degree-2 vertex whose neighbours have degree at most 2 gains no neighbour in one round
-- statement:
--   Let $V$ be a finite set with exactly $k\ge3$ elements and $G$ a graph on $V$. Let $v,a,b,a',b'\in V$ with $a\neq b$, such that $va,vb\in E(G)$, every neighbour of $v$ is $a$ or $b$, every neighbour of $a$ is $v$ or $a'$, and every neighbour of $b$ is $v$ or $b'$. Let $G_1$ be the graph after one round of the $C_k$-bootstrap process (it adds every pair $xy$, $x\neq y$, joined in $G$ by a path on exactly $k$ vertices). Then every neighbour of $v$ in $G_1$ is still $a$ or $b$:
--
--   $$\forall w:\ vw\in E(G_1)\ \Longrightarrow\ w\in\{a,b\}.$$
--
--   It is part of the Lean analysis of the lollipop $L_k$, which shows that for odd $k\ge5$ the $C_k$-process on $L_k$ fills in the complete graph but needs at least $(k+1)/2$ rounds; this gives the lower bound $M_{C_k}(n)\ge (k+1)/2$ for $n\ge k$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem C0b [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hV : Fintype.card V = k)
    {v a b a' b' : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (hN : ∀ w, G.Adj v w → w = a ∨ w = b)
    (hNa : ∀ u, G.Adj a u → u = v ∨ u = a') (hNb : ∀ u, G.Adj b u → u = v ∨ u = b') :
    ∀ w, (step k G).Adj v w → w = a ∨ w = b := by sorry

end Cycbp
