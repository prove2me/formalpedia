-- Prove2me | Theorems.hex_59.hex_8a.Thm_Cycbp_ShortAux_path_from
-- name    : Cycbp.ShortAux.path_from
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:48:20.758346+00:00
-- url     : https://prove2.me/theorems/598a94c2-4879-5a46-8c8a-0218e9854c71
-- title:
--   With a $k$-cycle and connectivity, every vertex starts a path on $k$ vertices
-- statement:
--   Let $V$ be a finite set, let $k\ge 2$, and let $G\le G_1$ be graphs on $V$ (every edge of $G$ is an edge of $G_1$), with $G$ connected. Assume $G$ contains a path on $k$ vertices $f(0),\dots,f(k-1)$ (distinct, consecutive ones adjacent in $G$) from $a=f(0)$ to $b=f(k-1)$, and that $a$ and $b$ are adjacent in $G_1$, so that $G_1$ contains a $k$-cycle.
--
--   Then for every vertex $x\in V$ there are a vertex $z$ and a path on exactly $k$ vertices in $G_1$ starting at $x$ and ending at $z$, i.e. $g(0)=x$, $g(k-1)=z$, the $g(t)$ for $t<k$ are distinct and consecutive ones are adjacent in $G_1$.
--
--   This captures the idea of Lemma 3.3 of Fabian, Morris and Szabó (every vertex is an end of a $k$-vertex path). It is used in the short case of the even-$k$ upper bound of Theorem 1.2: a vertex starting a $k$-vertex path in one round lies on a $k$-cycle in the next.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

theorem path_from [Fintype V] {G G1 : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hconn : G.Connected)
    (hle : G ≤ G1) {f : ℕ → V} {a b : V} (hf : IsPathFn G k f a b) (hab : G1.Adj a b) (x : V) :
    ∃ g : ℕ → V, ∃ z, IsPathFn G1 k g x z := by sorry

end ShortAux

end Cycbp
