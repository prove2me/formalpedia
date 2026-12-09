-- Prove2me | Theorems.hex_6a.hex_9c.Thm_KernelRamsey_bound_r66_g8
-- name    : KernelRamsey.bound_r66_g8
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T17:57:50.904064+00:00
-- url     : https://prove2.me/theorems/6a9ca0b0-046e-467d-a36a-dc3b894d1b29
-- title:
--   Paley graph on 101 vertices, search piece G8 (vertices 80 to 89)
-- statement:
--   For the Paley graph on $\mathbb{Z}/101\mathbb{Z}$ given as bit-mask rows, and for each vertex $p$ with $80 \le p < 90$, the clique search finds no clique of size $5$ among the neighbours of $p$ below $p$ in the graph. The pieces for all $p < 101$ are combined by the unrolling theorem to show that the graph has no clique of size $6$.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Evaluated Ramsey Bounds in Lean 4, version 1.0.0, 2026, doi:10.5281/zenodo.24505785.

import Mathlib
import Definitions.hex_70.hex_5f.Def_KernelRamsey_Mask
import Definitions.hex_c1.hex_ce.Def_KernelRamsey_Witnesses
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open KernelRamsey

theorem KernelRamsey.bound_r66_g8 :
    ∀ p : Nat, p < 90 → 80 ≤ p →
      noClique (rows_r66) p 5 ((2 ^ p - 1) &&& row (rows_r66) p) = true := by sorry
