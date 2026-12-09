-- Prove2me | Theorems.hex_88.hex_63.Thm_FMS1_StepBridge_hasKPath_of_iso
-- name    : FMS1.StepBridge.hasKPath_of_iso
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:37:42.635178+00:00
-- url     : https://prove2.me/theorems/886305c9-f4db-51dd-844b-04e9a1692dc4
-- title:
--   A copy of $C_k$ through the only new edge $xy$ gives a $k$-vertex path from $x$ to $y$
-- statement:
--   Let $k\ge 3$, let $V$ be any type of vertices, let $G$ and $G'$ be simple graphs on $V$, and let $x,y\in V$. Suppose that:
--
--   1. $S$ is a subgraph of $G'$ that is a copy of the cycle $C_k$, witnessed by a graph isomorphism from the cycle graph $C_k$ (vertices $0,\dots,k-1$, with $i$ adjacent to $i\pm1 \bmod k$) onto $S$ viewed as a graph on its own vertex set;
--   2. $xy$ is an edge of $S$;
--   3. every edge of $G'$ that is not an edge of $G$ is the pair $\{x,y\}$: whenever $u,v$ are adjacent in $G'$ but not in $G$, then $(u,v)=(x,y)$ or $(u,v)=(y,x)$.
--
--   Then $G$ contains a simple path on exactly $k$ vertices from $x$ to $y$, that is, a walk from $x$ to $y$ with exactly $k-1$ edges and no repeated vertex (`Cycbp.HasKPath G k x y`).
--
--   This is one direction of the identification of the paper's copy-counting step of the $C_k$-process with the path-based step used in the Lean proof: a new copy of $C_k$ created by adding the edge $xy$ must come from a $k$-vertex path between $x$ and $y$ in the old graph. That identification is used to transfer the bounds on running times to $M_{C_k}(n)$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

theorem hasKPath_of_iso {k : ℕ} (hk : 3 ≤ k) {G G' : SimpleGraph V} {x y : V} (S : G'.Subgraph)
    (e : cycleGraph k ≃g S.coe) (hS : S.Adj x y)
    (hnew : ∀ u v, G'.Adj u v → ¬ G.Adj u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    Cycbp.HasKPath G k x y := by sorry

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

end FMS1
