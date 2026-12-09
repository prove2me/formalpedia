-- Prove2me | Theorems.hex_a7.hex_c5.Thm_Cycbp_pathGraph_map_rev
-- name    : Cycbp.pathGraph_map_rev
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:31:48.524355+00:00
-- url     : https://prove2.me/theorems/a7c5b4ed-9d67-5aa9-97f8-9f299f786605
-- title:
--   The path $P_n$ is invariant under reversal $v \mapsto n-1-v$
-- statement:
--   Let $n$ be a natural number and let $P_n$ be the path graph on the vertices $0, 1, \dots, n-1$ with edges $\{j, j+1\}$. Let $\rho$ be the reversal permutation $\rho(v) = n - 1 - v$ of $\{0, \dots, n-1\}$. Then the image of $P_n$ under $\rho$ is $P_n$ itself:
--
--   $$
--   \rho(P_n) = P_n .
--   $$
--
--   This symmetry is used to transfer statements about the $C_k$-process on $P_n$ between the two ends of the path. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem pathGraph_map_rev (n : ℕ) :
    (pathGraph n).map (Fin.revPerm (n := n)).toEmbedding = pathGraph n := by sorry

end Cycbp
