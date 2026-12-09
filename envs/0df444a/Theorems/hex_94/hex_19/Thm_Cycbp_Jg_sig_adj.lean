-- Prove2me | Theorems.hex_94.hex_19.Thm_Cycbp_Jg_sig_adj
-- name    : Cycbp.Jg_sig_adj
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:56:53.091111+00:00
-- url     : https://prove2.me/theorems/9419afb9-ccf5-5d45-ae21-2f1691c52889
-- title:
--   The reflection $c_x\mapsto c_{j-x}$ is an automorphism of $J(k,j)$
-- statement:
--   Let $k\ge2$ and $j<k$ be natural numbers. The graph $J(k,j)$ (`Cycbp.Jg k j`) has vertex set $\{0,\dots,k-1\}$, the cycle edges $\{u,v\}$ with $u\ne v$ and $v-u\equiv\pm1\pmod k$, and the chord $\{0,j\}$. Let $\sigma(u)=(j-u)\bmod k$ (`Cycbp.sigF`). Then for all vertices $u,v$,
--   $$\sigma(u)\sigma(v)\in E(J(k,j))\iff uv\in E(J(k,j)).$$
--
--   This symmetry of $J(k,j)$ lets one half of the edges produced in each round be obtained from the other half by reflection, in the analysis of the $C_k$-process on a $k$-cycle with one chord, which leads to the chord theorem, a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section J

variable {k : ℕ}

theorem Jg_sig_adj (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (u v : Fin k) :
    (Jg k j).Adj (sigF (by omega) j u) (sigF (by omega) j v) ↔ (Jg k j).Adj u v := by sorry

end J

end Cycbp
