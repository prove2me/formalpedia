-- Prove2me | Theorems.hex_bd.hex_69.Thm_Cycbp_PP_top_iff
-- name    : Cycbp.PP_top_iff
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:34:26.988836+00:00
-- url     : https://prove2.me/theorems/bd69af5f-6c62-5422-9d11-ee3e14d44cb2
-- title:
--   $P_n^i$ is complete iff $n + k^2 - 4k + 2 \le (k-1)^i$
-- statement:
--   Let $k \ge 5$ be odd and $n \ge 2(k-1)$. Here $P_n$ is the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$, and $P_n^i$ (`Cycbp.PP k n i`) is the graph obtained after $i$ rounds of the $C_k$-bootstrap process started from $P_n$; one round adds, simultaneously, every pair of distinct vertices joined by a simple path on exactly $k$ vertices. Let $F = F(k) = k^2 - 4k + 2$ (`Cycbp.F`), the largest integer not of the form $\alpha(k-2) + \beta k$ with $\alpha, \beta \in \mathbb N$.
--
--   For every $i \ge 2$, the graph $P_n^i$ is the complete graph on $\{0, \dots, n-1\}$ if and only if
--
--   $$
--   n + F \le (k-1)^i .
--   $$
--
--   This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem PP_top_iff {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) : PP k n i = ⊤ ↔ n + F k ≤ (k - 1) ^ i := by sorry

end Cycbp
