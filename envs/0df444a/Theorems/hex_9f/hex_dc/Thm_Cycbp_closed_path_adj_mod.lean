-- Prove2me | Theorems.hex_9f.hex_dc.Thm_Cycbp_closed_path_adj_mod
-- name    : Cycbp.closed_path_adj_mod
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:43:43.396316+00:00
-- url     : https://prove2.me/theorems/9fdc67d2-0451-5618-8b0a-8bc766254d84
-- title:
--   In a $C_k$-closed graph, a path of length $\equiv 1 \pmod{k-2}$ has adjacent ends
-- statement:
--   Let $V$ be any type of vertices and $G$ a simple graph on $V$. Call $G$ *$k$-closed* if, whenever $x\ne y$ and $G$ contains a simple path on exactly $k$ vertices from $x$ to $y$, the vertices $x$ and $y$ are adjacent; the final graph of the $C_k$-process is an example.
--
--   A path function (`IsPathFn G m f x y`) is a map $f:\mathbb N\to V$ such that $m\ge 1$, $f(0)=x$, $f(m-1)=y$, $f(0),\dots,f(m-1)$ are pairwise distinct and $f(t)f(t+1)$ is an edge of $G$ for every $t+1<m$; that is, a simple path on $m$ vertices (of length $m-1$) from $x$ to $y$.
--
--   Let $k\ge 4$, let $G$ be $k$-closed, and let $f$ be a path function of $G$ on $m+1$ vertices (length $m$) from $x$ to $y$, where $m\bmod (k-2)=1$. Then
--   $$
--   xy\in E(G).
--   $$
--
--   This support lemma is used for the lower bound in the even case of Theorem 1.2 of the paper: applied to the final graph of the process on the path-with-triangle graph, it leads to the presence of the edge $v_\ell w_\ell$ there. In the Lean proof it replaces an appeal to the paper's Theorem 4.2(iii).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem closed_path_adj_mod {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hm : m % (k - 2) = 1) : G.Adj x y := by sorry

end Cycbp
