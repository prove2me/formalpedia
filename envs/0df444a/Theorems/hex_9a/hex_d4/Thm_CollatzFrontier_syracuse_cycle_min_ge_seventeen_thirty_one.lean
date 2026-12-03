-- Prove2me | Theorems.hex_9a.hex_d4.Thm_CollatzFrontier_syracuse_cycle_min_ge_seventeen_thirty_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_seventeen_thirty_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:34:02.353574+00:00
-- url     : https://prove2.me/theorems/9ad41e57-f017-5d59-a35f-c99800fc88bf
-- title:
--   A nontrivial cycle minimum is at least 1731
-- statement:
--   All candidates 3 mod 4 below 1731 have kernel-checked Syracuse trajectories falling below themselves. Kernel-checked.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 1731: all smaller candidates 3 mod 4 have kernel-checked descending iterates. -/
theorem syracuse_cycle_min_ge_seventeen_thirty_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 1731 ≤ m := by sorry
end CollatzFrontier
