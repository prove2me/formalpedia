-- Prove2me | Theorems.hex_a8.hex_98.Thm_Cycbp_upper
-- name    : Cycbp.upper
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:35:14.815544+00:00
-- url     : https://prove2.me/theorems/a898c9e2-6169-5843-a3a5-d2c4f95377ed
-- title:
--   Upper bound: $\tau_k(G) \le \max\{(k+1)/2,\ r(n,k)\}$ for odd $k \ge 5$
-- statement:
--   Let $k \ge 5$ be odd, let $n$ be a natural number and let $G$ be any simple graph on the vertex set $\{0, 1, \dots, n-1\}$. Consider the $C_k$-bootstrap process (`Cycbp.proc`): starting from $G_0 = G$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ of distinct vertices that are joined in $G_i$ by a simple path on exactly $k$ vertices (so that the new edge completes a copy of the cycle $C_k$); the running time $\tau_k(G)$ (`Cycbp.runTime`) is the least $i$ with $G_i = G_{i+1}$. Let $F = F(k) = k^2 - 4k + 2$ and $r(n,k)$ (`Cycbp.r`) is the least natural number $\rho$ with $n + F \le (k-1)^\rho$, i.e. $r(n,k) = \lceil \log_{k-1}(n + k^2 - 4k + 2) \rceil$. Then
--
--   $$
--   \tau_k(G) \le \max\Bigl\{ \frac{k+1}{2},\ r(n,k) \Bigr\}.
--   $$
--
--   (Since $k$ is odd, $(k+1)/2$ is an integer.)
--
--   For large $n$ the maximum equals $r(n,k) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$, so this is the upper bound for odd $k$ in Theorem 1.2 of Fabian, Morris and Szabó on the maximum running time $M_{C_k}(n)$, as formalised in Lean.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

open Classical in

theorem upper {n : ℕ} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph (Fin n)) :
    runTime k G ≤ max ((k + 1) / 2) (r n k) := by sorry

end Cycbp
