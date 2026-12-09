-- Prove2me | Theorems.hex_cc.hex_6f.Thm_Cycbp_cyc_nbrs
-- name    : Cycbp.cyc_nbrs
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:02:35.785386+00:00
-- url     : https://prove2.me/theorems/cc6f420e-54e2-5853-98a6-9bc78a487d76
-- title:
--   Neighbours of a vertex in the cycle $C_k$
-- statement:
--   Let $k \ge 2$ and consider the graph $J(k,1)$ on the vertex set $\{0, 1, \dots, k-1\}$ (`Cycbp.Jg k 1`): two distinct vertices $u, v$ are adjacent when $v - u \equiv \pm 1 \pmod k$, or when $\{u, v\} = \{0, 1\}$. (The chord $\{0,1\}$ is already a cycle edge, so for $k \ge 3$ this is the cycle $C_k$.) For an integer $s$ write $c_s$ for the vertex $s \bmod k$ (`Cycbp.cv`).
--
--   For every integer $s$ and every vertex $w$, if $w$ is adjacent to $c_s$ in $J(k,1)$, then
--
--   $$
--   w = c_{s-1} \quad\text{or}\quad w = c_{s+1}.
--   $$
--
--   This is a support lemma for the study of graphs on exactly $k$ vertices, used in showing that the cycle $C_k$ is stable under the $C_k$-process. That study feeds the bound $\tau_k(G) \le (k+1)/2$ for such graphs, part of the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem cyc_nbrs (hk2 : 2 ≤ k) (s : ℤ) (w : Fin k) (h : (Jg k 1).Adj (cv (by omega) s) w) :
    w = cv (by omega) (s - 1) ∨ w = cv (by omega) (s + 1) := by sorry

end Cycbp
