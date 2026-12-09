-- Prove2me | Theorems.hex_c8.hex_96.Thm_FMS1_maxRunningTime_cycleGraph_eq_maxRunTime
-- name    : FMS1.maxRunningTime_cycleGraph_eq_maxRunTime
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:38:41.330046+00:00
-- url     : https://prove2.me/theorems/c896df40-72b4-536d-9621-a9b70afdd6d9
-- title:
--   $M_{C_k}(n)$ equals the maximum running time of the path-based $C_k$-process
-- statement:
--   Let $k\ge 3$ and $n\ge 0$ be natural numbers. $M_{C_k}(n)$ denotes the maximum running time of the $C_k$-bootstrap percolation process over all starting graphs on $n$ vertices (`FMS1.maxRunningTime (cycleGraph k) n`): the maximum, over all simple graphs $G$ on the vertex set $\{0,1,\dots,n-1\}$, of the running time $\tau_{C_k}(G)$, the least $t\ge 0$ with $G_t=G_{t+1}$. Here $(G_i)_{i\ge0}$ is the $C_k$-process of the paper: $G_0=G$, and $G_{i}$ is obtained from $G_{i-1}$ by adding every pair $e$ of vertices for which the number of copies of the cycle $C_k$ (subgraphs isomorphic to $C_k$) in $G_{i-1}+e$ is strictly larger than in $G_{i-1}$.
--
--   On the other side, let $\tau_k(G)$ (`Cycbp.runTime k G`) be the least $i\ge 0$ with $G_i=G_{i+1}$ for the $C_k$-process in its path-based form (`Cycbp.proc`): starting from $G_0=G$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ with $x\neq y$ such that $G_i$ contains a simple path on exactly $k$ vertices (that is, with $k-1$ edges) from $x$ to $y$, and let $\mathrm{maxRunTime}_k(n)$ (`Cycbp.maxRunTime k n`) be the maximum of $\tau_k(G)$ over all simple graphs $G$ on $\{0,1,\dots,n-1\}$. Then
--
--   $$
--   M_{C_k}(n) = \mathrm{maxRunTime}_k(n).
--   $$
--
--   This is not a result of the paper; it is the bridge between the paper's definition of the maximum running time and the path-based formulation used in the Lean proof. It is used in each of the three cases of Theorem 1.2 ($k=3$, odd $k\ge 5$, even $k$) to transfer the bounds proved for the path-based process to $M_{C_k}(n)$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace FMS1

open SimpleGraph

theorem maxRunningTime_cycleGraph_eq_maxRunTime (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    maxRunningTime (cycleGraph k) n = Cycbp.maxRunTime k n := by sorry

end FMS1
