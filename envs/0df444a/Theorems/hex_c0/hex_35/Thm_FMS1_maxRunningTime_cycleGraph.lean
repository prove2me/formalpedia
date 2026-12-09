-- Prove2me | Theorems.hex_c0.hex_35.Thm_FMS1_maxRunningTime_cycleGraph
-- name    : FMS1.maxRunningTime_cycleGraph
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T00:50:19.935402+00:00
-- url     : https://prove2.me/theorems/c0350d7a-48f0-5ff4-8e38-c0ab6a51ad25
-- title:
--   Maximum running time of the $C_k$-bootstrap process (Theorem 1.2)
-- statement:
--   Let $k \ge 3$ be an integer and let $C_k$ be the cycle of length $k$. For $n \in \mathbb N$, let $M_{C_k}(n)$ be the maximum running time of the $C_k$-bootstrap percolation process over all starting graphs with $n$ vertices (Definition 1.1), where the running time $\tau_{C_k}(G)$ is the least $t \ge 0$ at which the process $(G_i)_{i \ge 0}$ with $G_0 = G$ satisfies $G_t = G_{t+1}$.
--
--   Then for all sufficiently large $n \in \mathbb N$, namely for all $n \ge N$ for some $N$ depending on $k$,
--
--   $$
--   M_{C_k}(n) = \begin{cases} \left\lceil \log_{k-1}\left(n + k^2 - 4k + 2\right) \right\rceil & \text{if } k \text{ is odd},\\[4pt] \left\lceil \log_{k-1}\left(2n + k^2 - 5k\right) \right\rceil & \text{if } k \text{ is even}. \end{cases}
--   $$
--
--   This determines the maximum running time exactly for every cycle, the first infinite family of graphs $H$ for which $M_H(n)$ is known precisely. It shows that $M_{C_k}(n)$ is of order $\log_{k-1} n$, with the values of $n$ at which it increases depending on the parity of $k$. The paper remarks that the identity holds only once $n$ is roughly larger than $k^{\binom k2}$; the statement does not specify $N$.
--
--   **Formalization Note** $C_k$ is Mathlib's `SimpleGraph.cycleGraph k` on `Fin k`, and $M_{C_k}(n)$ is `FMS1.maxRunningTime (cycleGraph k) n`, computed over simple graphs on the vertex set `Fin n`. "For sufficiently large $n$" is stated as `∃ N : ℕ, ∀ n : ℕ, N ≤ n → …`. The arguments of the logarithm are computed in $\mathbb R$ (no truncated subtraction), $\log_{k-1}$ is `Real.logb ((k : ℝ) - 1)`, the ceiling is `Int.ceil`, the parity test is `Odd k`, and the identity is an equation in $\mathbb Z$ with $M_{C_k}(n)$ cast from $\mathbb N$.
-- source:
--   D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3, https://arxiv.org/abs/2308.00498v3, Section 1.2 (The cycle bootstrap percolation process), Theorem 1.2 (thm:cycles), equation (1.1) (eq:cycles_main), main.tex l.161–169.

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace FMS1

open SimpleGraph

theorem maxRunningTime_cycleGraph (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        if Odd k then
          ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉
        else
          ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by sorry

end FMS1
