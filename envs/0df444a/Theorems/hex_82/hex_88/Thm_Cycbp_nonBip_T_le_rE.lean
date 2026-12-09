-- Prove2me | Theorems.hex_82.hex_88.Thm_Cycbp_nonBip_T_le_rE
-- name    : Cycbp.nonBip_T_le_rE
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:52:00.734753+00:00
-- url     : https://prove2.me/theorems/8288b578-fee5-51d0-a2a4-2c3a33950734
-- title:
--   If $(k-1)^T\le n$ with $T\ge 2$, then $T\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$
-- statement:
--   For natural numbers $n,k$ let $r_E(n,k)=\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (`Cycbp.rE n k`), defined as the least $\rho\in\mathbb N$ with $2n+k^2-5k\le (k-1)^\rho$ (`Nat.clog`), where $2n+k^2-5k$ is computed in $\mathbb N$ as $(2n+k^2)-5k$, truncated at $0$. Let $k\ge 4$, $T\ge 2$ and $n\in\mathbb N$ with $(k-1)^T\le n$. Then
--
--   $$T\le r_E(n,k).$$
--
--   **Role.** This arithmetic lemma lets one compare the target round $r_E(n,k)$ with explicit thresholds when $n$ is large. It is used in assembling the even-case upper bound for connected non-bipartite graphs (every pair of distinct vertices is adjacent at round $r_E(n,k)$) in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

theorem nonBip_T_le_rE {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ rE n k := by sorry

end Cycbp
