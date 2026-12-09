-- Prove2me | Theorems.hex_4c.hex_20.Thm_FMS1_hStep_cycleGraph_eq_step
-- name    : FMS1.hStep_cycleGraph_eq_step
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:38:28.022477+00:00
-- url     : https://prove2.me/theorems/4c20b2bc-5922-5dc6-a4d6-53fd2540828a
-- title:
--   The copy-counting $C_k$-process step equals the path-based step
-- statement:
--   Let $k\ge 3$, let $V$ be a finite type of vertices and let $G$ be a simple graph on $V$. Write $n_{C_k}(G)$ for the number of copies of the cycle $C_k$ in $G$ (subgraphs isomorphic to $C_k$), and $G+e$ for $G$ with the pair $e$ added.
--
--   The paper's one-step operator of the $C_k$-bootstrap percolation process (`FMS1.hStep (cycleGraph k) G`) adds to $G$ every pair $e$ of vertices with $n_{C_k}(G+e)>n_{C_k}(G)$. The path-based step (`Cycbp.step k G`) adds to $G$ every pair $xy$ with $x\ne y$ such that $G$ contains a simple path on exactly $k$ vertices from $x$ to $y$ (a walk with $k-1$ edges and no repeated vertex). The theorem states that these two graphs coincide:
--
--   $$
--   G\ \cup\ \{\,e : n_{C_k}(G+e)>n_{C_k}(G)\,\} \;=\; G\ \cup\ \{\,xy : x\neq y,\ G \text{ has a path on } k \text{ vertices from } x \text{ to } y\,\}.
--   $$
--
--   This is not a result of the paper; it identifies the paper's definition of the $C_k$-process with the path-based formulation used throughout the Lean proof. It yields that the two processes, their running times and their maximum running times agree, which is how the bounds proved in the path-based language are transferred to $M_{C_k}(n)$ in Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

variable [Fintype V] {W : Type*}

end StepBridge

open StepBridge

theorem hStep_cycleGraph_eq_step {V : Type*} [Fintype V] (k : ℕ) (hk : 3 ≤ k)
    (G : SimpleGraph V) : hStep (cycleGraph k) G = Cycbp.step k G := by sorry

end FMS1
