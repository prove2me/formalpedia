-- Prove2me | Theorems.hex_d8.hex_e4.Thm_Cycbp_far_pairs
-- name    : Cycbp.far_pairs
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:07:53.84958+00:00
-- url     : https://prove2.me/theorems/d8e40ed3-6bce-5976-89c5-1e600671a4a6
-- title:
--   Far pairs: ends of a path on $m\ge k$ vertices are adjacent by round $\max((k+1)/2,\,r(m,k))$
-- statement:
--   Let $k\ge5$ be odd, let $G$ be a graph on a vertex set $V$, and suppose $G$ contains a path on $m$ vertices from $x$ to $y$, where $m\ge k$. A *path on $m$ vertices* from $x$ to $y$ is a sequence $p_0,\dots,p_{m-1}$ of distinct vertices with $p_0=x$, $p_{m-1}=y$ and $p_ip_{i+1}$ an edge for every $i<m-1$. Here, for a natural number $k$ and a graph $G$, the $C_k$-bootstrap process is the sequence $G_0=G$, $G_{i+1}=G_i\cup\{xy : x\neq y,\ G_i \text{ contains a path on exactly } k \text{ vertices from } x \text{ to } y\}$, so that each round adds simultaneously every pair that would close a copy of the cycle $C_k$. Let
--
--   $$r(m,k)=\min\{\rho\in\mathbb N:\ m+k^2-4k+2\le (k-1)^{\rho}\}=\big\lceil \log_{k-1}(m+k^2-4k+2)\big\rceil .$$
--
--   Then
--
--   $$xy\in E\big(G_R\big),\qquad R=\max\Big(\frac{k+1}{2},\ r(m,k)\Big),$$
--
--   where $(k+1)/2$ is an integer since $k$ is odd.
--
--   This is the paper's 'far pairs' theorem, stated in the form used by the upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(n+k^2-4k+2)\rceil$ in Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_fc.hex_47.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem far_pairs (hk5 : 5 ≤ k) (hko : k % 2 = 1) {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} {x y : V}
    (hf : IsPathFn G m f x y) (hkm : k ≤ m) :
    (proc k G (max ((k + 1) / 2) (r m k))).Adj x y := by sorry

end Cycbp
