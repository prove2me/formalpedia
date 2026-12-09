-- Prove2me | Theorems.hex_b2.hex_8e.Thm_Cycbp_proc_coloring
-- name    : Cycbp.proc_coloring
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:52:21.720846+00:00
-- url     : https://prove2.me/theorems/b28ee36b-0a29-5826-adf9-03accb220d9e
-- title:
--   For even $k$ the $C_k$-process preserves a proper $2$-colouring
-- statement:
--   Let $k$ be even and let $G$ be a graph on a vertex set $V$ with a proper $2$-colouring $c:V\to\{\text{true},\text{false}\}$ (adjacent vertices receive different colours). Here the $C_k$-bootstrap process is the following: from a graph $G$ one round produces the graph $G'$ in which two vertices $x,y$ are adjacent if they are adjacent in $G$, or if $x\neq y$ and $G$ contains a path on exactly $k$ vertices (that is, $k-1$ edges) from $x$ to $y$, so that adding $xy$ closes a copy of $C_k$. Write $G_i$ for the graph after $i$ rounds, with $G_0=G$ (`Cycbp.proc k G i`).
--
--   Then $c$ remains a proper colouring of every $G_i$: for every $i\ge 0$ and all vertices $x,y$,
--
--   $$
--   xy\in E(G_i)\ \Longrightarrow\ c(x)\ne c(y).
--   $$
--
--   In particular, a bipartite graph stays bipartite, with the same colour classes, throughout the process.
--
--   In the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó this plays the role of their Lemma 3.2. It is used in the even-$k$ upper bound: same-colour pairs are never added, so in a connected bipartite graph the process is complete once all opposite-colour pairs are edges.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

universe u

theorem proc_coloring {V : Type u} {k : ℕ} (heven : Even k) {G : SimpleGraph V}
    (c : G.Coloring Bool) : ∀ (i : ℕ) (x y : V), (proc k G i).Adj x y → c x ≠ c y := by sorry

end Cycbp
