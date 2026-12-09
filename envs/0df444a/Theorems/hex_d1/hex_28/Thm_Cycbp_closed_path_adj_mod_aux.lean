-- Prove2me | Theorems.hex_d1.hex_28.Thm_Cycbp_closed_path_adj_mod_aux
-- name    : Cycbp.closed_path_adj_mod_aux
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:43:31.431228+00:00
-- url     : https://prove2.me/theorems/d128764a-a209-551b-8754-62460d7eff83
-- title:
--   In a $C_k$-closed graph, a path of length $\equiv 1 \pmod{k-2}$ has adjacent ends (all lengths at once)
-- statement:
--   Let $V$ be any type of vertices and $G$ a simple graph on $V$. Call $G$ *$k$-closed* if, whenever $x\ne y$ and $G$ contains a simple path on exactly $k$ vertices from $x$ to $y$, the vertices $x$ and $y$ are adjacent; the final graph of the $C_k$-process is an example.
--
--   A path function (`IsPathFn G m f x y`) is a map $f:\mathbb N\to V$ such that $m\ge 1$, $f(0)=x$, $f(m-1)=y$, $f(0),\dots,f(m-1)$ are pairwise distinct and $f(t)f(t+1)$ is an edge of $G$ for every $t+1<m$; that is, a simple path on $m$ vertices (of length $m-1$) from $x$ to $y$.
--
--   Let $k\ge 4$ and let $G$ be $k$-closed. Then for every $m\in\mathbb N$, every map $f$ and all vertices $x,y$: if $f$ is a path function of $G$ on $m+1$ vertices (length $m$) from $x$ to $y$ and $m\bmod (k-2)=1$, then $x$ and $y$ are adjacent in $G$:
--   $$
--   m\equiv 1 \pmod{k-2}\ \Longrightarrow\ xy\in E(G).
--   $$
--
--   This is the form of the statement quantified over all lengths $m$, convenient for induction on $m$. It is a support lemma for the lower bound in the even case of Theorem 1.2 of the paper, used to show that $v_\ell w_\ell$ is an edge of the final graph of the process on the path-with-triangle graph.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem closed_path_adj_mod_aux {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) :
    ∀ m : ℕ, ∀ (f : ℕ → V) (x y : V), IsPathFn G (m + 1) f x y → m % (k - 2) = 1 →
      G.Adj x y := by sorry

end Cycbp
