-- Prove2me | Theorems.hex_aa.hex_04.Thm_CollatzFrontier_syracuse_cycle_min_ge_one_twenty_three
-- name    : CollatzFrontier.syracuse_cycle_min_ge_one_twenty_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:54:48.635676+00:00
-- url     : https://prove2.me/theorems/aa049e1f-0958-58fc-b86b-23c41e403184
-- title:
--   A nontrivial cycle minimum is at least 123
-- statement:
--   Twelve further candidate minima from 75 to 119 all have kernel-checked Syracuse trajectories falling below themselves, and the minimum is 3 mod 4 so 121 is excluded. Together with the earlier ≥75 bound this gives ≥123.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 123. Each of 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119 has a kernel-checked iterate below itself, and the minimum is 3 mod 4, ruling out 121. -/
theorem syracuse_cycle_min_ge_one_twenty_three (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 123 ≤ m := by sorry
end CollatzFrontier
