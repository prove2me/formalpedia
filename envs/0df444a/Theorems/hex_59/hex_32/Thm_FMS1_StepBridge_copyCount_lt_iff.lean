-- Prove2me | Theorems.hex_59.hex_32.Thm_FMS1_StepBridge_copyCount_lt_iff
-- name    : FMS1.StepBridge.copyCount_lt_iff
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:38:11.988591+00:00
-- url     : https://prove2.me/theorems/5932e216-ab1b-5e9f-918f-bf62dc68ff7c
-- title:
--   Adding edges increases the number of copies of $H$ iff some copy of $H$ uses a new edge
-- statement:
--   Let $V$ be a finite type of vertices and let $G\le G'$ be simple graphs on $V$, so that every edge of $G$ is an edge of $G'$. Let $H$ be any simple graph (on an arbitrary vertex type $W$). Write $n_H(G)$ for the number of copies of $H$ in $G$, that is, the number of subgraphs of $G$ isomorphic to $H$ (Mathlib's `copyCount`). Then
--
--   $$
--   n_H(G) < n_H(G') \iff \exists\, S\subseteq G' \text{ with } S\cong H \text{ and an edge } uv \text{ of } S \text{ with } uv\notin E(G).
--   $$
--
--   In words: the number of copies of $H$ strictly increases when passing from $G$ to $G'$ if and only if there is a subgraph $S$ of $G'$ that is isomorphic to $H$ (as a graph on its own vertex set) and contains an edge $uv$ that is not an edge of $G$.
--
--   This is a support lemma for identifying the paper's copy-counting step of the $C_k$-process (add $e$ whenever $n_{C_k}(G+e)>n_{C_k}(G)$) with the path-based step used in the Lean proof; that identification is used to transfer the bounds on running times to $M_{C_k}(n)$ in the proof of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

variable [Fintype V] {W : Type*}

theorem copyCount_lt_iff {G G' : SimpleGraph V} (h : G ≤ G') (H : SimpleGraph W) :
    G.copyCount H < G'.copyCount H ↔
      ∃ S : G'.Subgraph, Nonempty (H ≃g S.coe) ∧ ∃ u v, S.Adj u v ∧ ¬ G.Adj u v := by sorry

end StepBridge

open StepBridge

end FMS1
