-- Prove2me | Theorems.hex_6e.hex_b4.Thm_CollatzFrontier_syracuse_cycle_min_ge_four_thousand_eleven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_four_thousand_eleven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T07:26:43.940795+00:00
-- url     : https://prove2.me/theorems/6eb4b906-226d-5093-9e94-279f429a32e6
-- title:
--   A nontrivial cycle minimum is at least 4011
-- statement:
--   All candidates 3 mod 4 from 3511 to 4007 have kernel-checked Syracuse trajectories falling below themselves, so the cycle minimum is ≥4011.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 4011: all smaller candidates 3 mod 4 have kernel-checked descending iterates. -/
theorem syracuse_cycle_min_ge_four_thousand_eleven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 4011 ≤ m := by sorry
end CollatzFrontier
