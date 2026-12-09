-- Prove2me | Theorems.hex_b0.hex_15.Thm_FMS1_maxRunningTime_cycleGraph_even
-- name    : FMS1.maxRunningTime_cycleGraph_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:53:03.812637+00:00
-- url     : https://prove2.me/theorems/b0158b3c-56f1-5d85-aad5-ee219e678774
-- title:
--   Theorem 1.2 for even $k$: $M_{C_k}(n)=\lceil\log_{k-1}(2n+k^2-5k)\rceil$ for large $n$
-- statement:
--   Let $k\ge 3$ be an even natural number (so $k\ge 4$). For $n\ge 0$, $M_{C_k}(n)$ denotes the maximum running time of the $C_k$-bootstrap percolation process over all starting graphs on $n$ vertices (`FMS1.maxRunningTime (cycleGraph k) n`): the maximum, over all simple graphs $G$ on the vertex set $\{0,1,\dots,n-1\}$, of the running time $\tau_{C_k}(G)$, the least $t\ge 0$ with $G_t=G_{t+1}$. Here $(G_i)_{i\ge0}$ is the $C_k$-process of the paper: $G_0=G$, and $G_{i}$ is obtained from $G_{i-1}$ by adding every pair $e$ of vertices for which the number of copies of the cycle $C_k$ (subgraphs isomorphic to $C_k$) in $G_{i-1}+e$ is strictly larger than in $G_{i-1}$.
--
--   Then there is $N\in\mathbb N$ such that for every $n\ge N$,
--
--   $$
--   M_{C_k}(n) = \left\lceil \log_{k-1}\!\left(2n + k^2 - 5k\right) \right\rceil ,
--   $$
--
--   where $\log_{k-1}$ is the real logarithm to base $k-1$ and $\lceil\cdot\rceil$ is the integer ceiling (the equality is between integers).
--
--   This is the case of even $k$ of Theorem 1.2 of Fabian, Morris and Szabó, "Slow graph bootstrap percolation I: Cycles". Together with the case $k=3$ and the case of odd $k\ge 5$ it gives the full theorem.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace FMS1

open SimpleGraph

theorem maxRunningTime_cycleGraph_even (k : ℕ) (hk : 3 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by sorry

end FMS1
