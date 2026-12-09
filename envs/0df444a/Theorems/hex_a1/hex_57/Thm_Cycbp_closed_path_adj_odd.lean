-- Prove2me | Theorems.hex_a1.hex_57.Thm_Cycbp_closed_path_adj_odd
-- name    : Cycbp.closed_path_adj_odd
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:44:20.071316+00:00
-- url     : https://prove2.me/theorems/a1579214-60a7-54f0-a0c2-c8028d60bedf
-- title:
--   In a $C_k$-closed graph ($k$ even), a path of odd length at least $k^2$ has adjacent ends
-- statement:
--   Let $V$ be any type of vertices and $G$ a simple graph on $V$. Call $G$ *$k$-closed* if, whenever $x\ne y$ and $G$ contains a simple path on exactly $k$ vertices from $x$ to $y$, the vertices $x$ and $y$ are adjacent; the final graph of the $C_k$-process is an example.
--
--   A path function (`IsPathFn G m f x y`) is a map $f:\mathbb N\to V$ such that $m\ge 1$, $f(0)=x$, $f(m-1)=y$, $f(0),\dots,f(m-1)$ are pairwise distinct and $f(t)f(t+1)$ is an edge of $G$ for every $t+1<m$; that is, a simple path on $m$ vertices (of length $m-1$) from $x$ to $y$.
--
--   Let $k\ge 4$ be even, let $G$ be $k$-closed, and let $f$ be a path function of $G$ on $m+1$ vertices (length $m$) from $x$ to $y$, where $m$ is odd and $m\ge k^2$. Then
--   $$
--   xy\in E(G).
--   $$
--
--   This support lemma is used for the lower bound in the even case of Theorem 1.2 of the paper: applied to the final graph of the process on the path-with-triangle graph $P^\Delta_\ell$, it shows that $v_\ell w_\ell$ is an edge there. In the Lean proof it replaces an appeal to the paper's Theorem 4.2(iii).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem closed_path_adj_odd {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (heven : Even k) (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hodd : Odd m) (hm : k ^ 2 ≤ m) : G.Adj x y := by sorry

end Cycbp
