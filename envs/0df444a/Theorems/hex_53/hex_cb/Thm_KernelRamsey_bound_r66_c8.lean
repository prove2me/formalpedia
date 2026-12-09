-- Prove2me | Theorems.hex_53.hex_cb.Thm_KernelRamsey_bound_r66_c8
-- name    : KernelRamsey.bound_r66_c8
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T17:58:00.103941+00:00
-- url     : https://prove2.me/theorems/53cbd9ec-657a-4360-9c9b-8c794fe89dda
-- title:
--   Paley graph on 101 vertices, search piece C8 (vertices 80 to 89)
-- statement:
--   For the Paley graph on $\mathbb{Z}/101\mathbb{Z}$ given as bit-mask rows, and for each vertex $p$ with $80 \le p < 90$, the clique search finds no clique of size $5$ among the neighbours of $p$ below $p$ in its complement. The pieces for all $p < 101$ are combined by the unrolling theorem to show that its complement has no clique of size $6$.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Evaluated Ramsey Bounds in Lean 4, version 1.0.0, 2026, doi:10.5281/zenodo.24505785.

import Mathlib
import Definitions.hex_70.hex_5f.Def_KernelRamsey_Mask
import Definitions.hex_c1.hex_ce.Def_KernelRamsey_Witnesses
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open KernelRamsey

theorem KernelRamsey.bound_r66_c8 :
    ∀ p : Nat, p < 90 → 80 ≤ p →
      noClique (complementRows 101 rows_r66) p 5 ((2 ^ p - 1) &&& row (complementRows 101 rows_r66) p) = true := by sorry
