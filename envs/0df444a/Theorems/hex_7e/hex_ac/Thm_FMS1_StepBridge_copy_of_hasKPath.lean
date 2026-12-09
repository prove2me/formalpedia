-- Prove2me | Theorems.hex_7e.hex_ac.Thm_FMS1_StepBridge_copy_of_hasKPath
-- name    : FMS1.StepBridge.copy_of_hasKPath
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:38:03.621674+00:00
-- url     : https://prove2.me/theorems/7eaced45-9358-583c-8db7-5442dfa9cd41
-- title:
--   A $k$-vertex path from $x$ to $y$ plus the edge $xy$ is a copy of $C_k$
-- statement:
--   Let $k\ge 3$, let $V$ be any type of vertices, let $G$ be a simple graph on $V$, and let $x,y\in V$. Suppose $G$ contains a simple path on exactly $k$ vertices from $x$ to $y$, that is, a walk from $x$ to $y$ with exactly $k-1$ edges and no repeated vertex (`Cycbp.HasKPath G k x y`). Let $G+xy$ denote the graph $G$ with the pair $\{x,y\}$ added as an edge (`G ⊔ fromEdgeSet {s(x, y)}`). Then there is a subgraph $S$ of $G+xy$ such that
--
--   1. $S$ is isomorphic to the cycle graph $C_k$ (vertices $0,\dots,k-1$, with $i$ adjacent to $i\pm1 \bmod k$), as a graph on its own vertex set, and
--   2. $xy$ is an edge of $S$.
--
--   This is the converse direction of the identification of the paper's copy-counting step of the $C_k$-process with the path-based step used in the Lean proof: closing a $k$-vertex path by the edge between its endpoints creates a copy of $C_k$ through that edge. That identification is used to transfer the bounds on running times to $M_{C_k}(n)$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

theorem copy_of_hasKPath {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph V} {x y : V}
    (hp : Cycbp.HasKPath G k x y) :
    ∃ S : (G ⊔ fromEdgeSet {s(x, y)}).Subgraph, Nonempty (cycleGraph k ≃g S.coe) ∧ S.Adj x y := by sorry

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1
