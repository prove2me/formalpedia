-- Prove2me | Theorems.hex_83.hex_30.Thm_Cycbp_extract_case2
-- name    : Cycbp.extract_case2
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:29:32.895933+00:00
-- url     : https://prove2.me/theorems/8330b593-2872-5392-85e2-25fa25473413
-- title:
--   Extraction lemma, case 2: a short path and a $k$-path sharing at most one vertex ($k$ odd)
-- statement:
--   Let $k\ge5$, let $G$ be a graph on a vertex set $V$ (with decidable equality), and let $x,y,a,b\in V$ and $d\in\mathbb N$. Assume $G$ contains a path $P=p_0,\dots,p_d$ on $d+1$ vertices from $x$ to $y$, with $d+2\le k$, and a path $Q=q_0,\dots,q_{k-1}$ on $k$ vertices from $a$ to $b$. A *path on $m$ vertices* from $x$ to $y$ is a sequence $p_0,\dots,p_{m-1}$ of distinct vertices with $p_0=x$, $p_{m-1}=y$ and $p_ip_{i+1}$ an edge for every $i<m-1$. Say that a finite vertex set $M$ and a sequence $W$ form an *extraction* for $(x,y)$ if: $W_0,\dots,W_{k-1}$ is a path on $k$ vertices in $G$ (between some two vertices), all $W_t$ ($t<k$) lie in $M$, $x,y\in M$, $|M|+3\le 2k$, and every $z\in M$ is joined to some $W_t$ ($t<k$) by a walk in $G$ all of whose vertices lie in $M$. Assume further that $k$ is odd, that $P$ and $Q$ have at most one vertex in common, i.e. $|\{p_0,\dots,p_d\}\cap\{q_0,\dots,q_{k-1}\}|\le1$, and that $a$ is reachable from $x$ in $G$ (they lie in the same connected component). Then
--
--   $$\exists\,M,W:\ (M,W)\ \text{is an extraction for } (x,y).$$
--
--   This is part of the paper's 'extraction lemma', which supplies the $k$-path $W$ and the vertex set $M$ used in the proof of the 'close pairs' theorem, a step of the proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_01.hex_09.Def_Cycbp_Extract

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

section Core

variable (hk5 : 5 ≤ k) {x y : V} {d : ℕ} {p : ℕ → V} (hP : IsPathFn G (d + 1) p x y)
  (hd : d + 2 ≤ k) {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b)

include hk5 hP hd hQ

theorem extract_case2 (hko : k % 2 = 1) (h1 : (pset (d + 1) p ∩ pset k q).card ≤ 1)
    (hreach : G.Reachable x a) : ∃ M W, Extracted G k x y M W := by sorry

end Core

end Cycbp
