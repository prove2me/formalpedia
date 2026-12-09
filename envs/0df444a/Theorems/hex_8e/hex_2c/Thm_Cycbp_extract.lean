-- Prove2me | Theorems.hex_8e.hex_2c.Thm_Cycbp_extract
-- name    : Cycbp.extract
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:29:48.920865+00:00
-- url     : https://prove2.me/theorems/8e2c8ce1-8e71-5585-b607-890388d24139
-- title:
--   Extraction lemma: a $k$-path and a vertex set of size between $k+1$ and $2k-3$ around a short path
-- statement:
--   Let $k\ge5$, let $G$ be a graph on a finite vertex set $V$, and let $x,y,a,b\in V$ and $d\in\mathbb N$. Assume $G$ contains a path $P=p_0,\dots,p_d$ on $d+1$ vertices from $x$ to $y$, with $d+2\le k$, and a path $Q=q_0,\dots,q_{k-1}$ on $k$ vertices from $a$ to $b$. A *path on $m$ vertices* from $x$ to $y$ is a sequence $p_0,\dots,p_{m-1}$ of distinct vertices with $p_0=x$, $p_{m-1}=y$ and $p_ip_{i+1}$ an edge for every $i<m-1$. Say that a finite vertex set $M$ and a sequence $W$ form an *extraction* for $(x,y)$ if: $W_0,\dots,W_{k-1}$ is a path on $k$ vertices in $G$ (between some two vertices), all $W_t$ ($t<k$) lie in $M$, $x,y\in M$, $|M|+3\le 2k$, and every $z\in M$ is joined to some $W_t$ ($t<k$) by a walk in $G$ all of whose vertices lie in $M$. Assume further that $k$ is odd, that $a$ is reachable from $x$ in $G$, and that the connected component of $x$ has at least $k+1$ vertices. Then there is an extraction $(M,W)$ for $(x,y)$ with in addition $|M|\ge k+1$; that is,
--
--   $$\exists\,M,W:\ (M,W)\ \text{is an extraction for } (x,y)\ \text{and}\ k+1\le |M|\le 2k-3.$$
--
--   This is the paper's 'extraction lemma' (with the padding of $M$ to $k+1$ vertices); it supplies the $k$-path $W$ and the vertex set $M$ used in the proof of the 'close pairs' theorem, a step of the proof of Theorem 1.2 for odd $k$.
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

open Classical in

theorem extract [Fintype V] (hko : k % 2 = 1) (hreach : G.Reachable x a)
    (hbig : k + 1 ≤ (Finset.univ.filter (G.Reachable x)).card) :
    ∃ M W, Extracted G k x y M W ∧ k + 1 ≤ M.card := by sorry

end Core

end Cycbp
