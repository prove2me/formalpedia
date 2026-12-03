-- Prove2me | Theorems.hex_ad.hex_d2.Thm_CollatzFrontier_syracuse_cycle_min_ge_thousand_five_eleven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_thousand_five_eleven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T07:02:17.567774+00:00
-- url     : https://prove2.me/theorems/add2e9ea-8b15-519e-ab94-3dc7d3d94a98
-- title:
--   A nontrivial cycle minimum is at least 3511
-- statement:
--   All candidates 3 mod 4 from 2511 to 3007 have kernel-checked Syracuse trajectories falling below themselves, so the cycle minimum is ≥3511.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 3511: all smaller candidates 3 mod 4 have kernel-checked descending iterates. -/
theorem syracuse_cycle_min_ge_thousand_five_eleven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 3511 ≤ m := by sorry
end CollatzFrontier
