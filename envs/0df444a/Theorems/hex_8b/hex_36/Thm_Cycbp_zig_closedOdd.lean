-- Prove2me | Theorems.hex_8b.hex_36.Thm_Cycbp_zig_closedOdd
-- name    : Cycbp.zig_closedOdd
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:44:07.564458+00:00
-- url     : https://prove2.me/theorems/8b36aab6-c749-5abf-9203-ba92f302eb4f
-- title:
--   Zig-zag paths along a path in a $C_k$-closed graph
-- statement:
--   Let $V$ be any type of vertices and $G$ a simple graph on $V$. Call $G$ *$k$-closed* if, whenever $x\ne y$ and $G$ contains a simple path on exactly $k$ vertices from $x$ to $y$, the vertices $x$ and $y$ are adjacent; the final graph of the $C_k$-process is an example.
--
--   A path function (`IsPathFn G m f x y`) is a map $f:\mathbb N\to V$ such that $m\ge 1$, $f(0)=x$, $f(m-1)=y$, $f(0),\dots,f(m-1)$ are pairwise distinct and $f(t)f(t+1)$ is an edge of $G$ for every $t+1<m$; that is, a simple path on $m$ vertices (of length $m-1$) from $x$ to $y$.
--
--   Let $k\ge 4$, let $G$ be $k$-closed, and let $f$ be a path function of $G$ on $m+1$ vertices (from $x$ to $y$). Then for all $j,n,a\in\mathbb N$ and every map $g$ such that
--
--   1. $g$ is a path function of $G$ on $n$ vertices from $f(0)$ to $f(a)$,
--   2. every vertex $g(i)$ with $i<n$ equals $f(l)$ for some $l\le a+1$,
--   3. $a+j(k-2)+1\le m$,
--
--   there is a map $g'$ which is a path function of $G$ on $n+2j$ vertices from $f(0)$ to $f\bigl(a+j(k-2)\bigr)$, and every vertex $g'(i)$ with $i<n+2j$ equals $f(l)$ for some $l\le a+j(k-2)+1$.
--
--   The new path is obtained by $j$ rounds of moving up $k-1$ steps and back $1$ step along $f$. This is a support lemma for the presence of the edge $v_\ell w_\ell$ in the final graph, in the lower bound for even $k$ in the Lean proof of Theorem 1.2 of the paper.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

universe u

theorem zig_closedOdd {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) :
    ∀ (j n a : ℕ) (g : ℕ → V), IsPathFn G n g (f 0) (f a) →
      (∀ i, i < n → ∃ l, l ≤ a + 1 ∧ g i = f l) → a + j * (k - 2) + 1 ≤ m →
      ∃ g' : ℕ → V, IsPathFn G (n + 2 * j) g' (f 0) (f (a + j * (k - 2))) ∧
        ∀ i, i < n + 2 * j → ∃ l, l ≤ a + j * (k - 2) + 1 ∧ g' i = f l := by sorry

end Cycbp
