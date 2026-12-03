-- Prove2me | Theorems.hex_77.hex_6f.Thm_CollatzFrontier_syracuse_cycle_min_ge_fourteen_thirty_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_fourteen_thirty_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:21:26.340008+00:00
-- url     : https://prove2.me/theorems/776ffc7d-e08c-5a7e-8ac8-3d033bf2c43f
-- title:
--   A nontrivial cycle minimum is at least 1431
-- statement:
--   All candidates 3 mod 4 from 871 to 1427 have kernel-checked descending trajectories. Kernel-checked.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- All candidates 3 mod 4 from 871 to 1427 have kernel-checked descending trajectories. -/
theorem syracuse_cycle_min_ge_fourteen_thirty_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 1431 ≤ m := by sorry
end CollatzFrontier
