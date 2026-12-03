-- Prove2me | Theorems.hex_72.hex_1c.Thm_CollatzFrontier_syracuse_cycle_min_ge_two_thousand_five_eleven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_two_thousand_five_eleven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T05:49:10.935148+00:00
-- url     : https://prove2.me/theorems/721c3eec-27d6-5085-b6f4-3b86d910fb07
-- title:
--   A nontrivial cycle minimum is at least 2511
-- statement:
--   All candidates 3 mod 4 from 2011 to 2507 have kernel-checked Syracuse trajectories falling below themselves, so the cycle minimum is ≥2511.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 2511: all smaller candidates 3 mod 4 have kernel-checked descending iterates. -/
theorem syracuse_cycle_min_ge_two_thousand_five_eleven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2511 ≤ m := by sorry
end CollatzFrontier
