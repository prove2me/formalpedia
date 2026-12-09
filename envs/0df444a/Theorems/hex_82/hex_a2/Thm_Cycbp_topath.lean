-- Prove2me | Theorems.hex_82.hex_a2.Thm_Cycbp_topath
-- name    : Cycbp.topath
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:06:57.728234+00:00
-- url     : https://prove2.me/theorems/82a27d9d-8a98-5a63-906d-70aa85972547
-- title:
--   Transfer from the path graph: ends of $P_m$ adjacent in $P_m^t$ implies ends of an $m$-vertex path adjacent in $G_t$
-- statement:
--   Let $k,m,t\in\mathbb N$, let $G$ be a graph on a vertex set $V$, and suppose $G$ contains a path on $m$ vertices from $x$ to $y$. A *path on $m$ vertices* from $x$ to $y$ is a sequence $p_0,\dots,p_{m-1}$ of distinct vertices with $p_0=x$, $p_{m-1}=y$ and $p_ip_{i+1}$ an edge for every $i<m-1$. For $n\ge1$ let $P_n$ be the path graph on $\{0,1,\dots,n-1\}$ with edges $\{i,i+1\}$, and let $P_n^t$ be the graph obtained after $t$ rounds of the $C_k$-bootstrap process started from $P_n$ (so $P_n^0=P_n$). Here, for a natural number $k$ and a graph $G$, the $C_k$-bootstrap process is the sequence $G_0=G$, $G_{i+1}=G_i\cup\{xy : x\neq y,\ G_i \text{ contains a path on exactly } k \text{ vertices from } x \text{ to } y\}$, so that each round adds simultaneously every pair that would close a copy of the cycle $C_k$. If the end vertices $0$ and $m-1$ are adjacent in $P_m^t$, then
--
--   $$xy\in E(G_t).$$
--
--   This is the paper's lemma 'topath' (a consequence of monotonicity of the process); it reduces statements about pairs joined by a path in an arbitrary graph to the path graph, in the 'far pairs' part of the proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_fc.hex_47.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem topath {G : SimpleGraph V} {m t : ℕ} {f : ℕ → V} {x y : V} (hf : IsPathFn G m f x y)
    (h : (PP k m t).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩) : (proc k G t).Adj x y := by sorry

end Cycbp
