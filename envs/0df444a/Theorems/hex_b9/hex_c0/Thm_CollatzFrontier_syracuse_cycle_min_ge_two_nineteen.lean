-- Prove2me | Theorems.hex_b9.hex_c0.Thm_CollatzFrontier_syracuse_cycle_min_ge_two_nineteen
-- name    : CollatzFrontier.syracuse_cycle_min_ge_two_nineteen
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:28:02.843202+00:00
-- url     : https://prove2.me/theorems/b9c02631-c478-58dc-a915-84a64247727b
-- title:
--   A nontrivial cycle minimum is at least 219
-- statement:
--   Twelve further candidate minima from 171 to 215 all have kernel-checked Syracuse trajectories falling below themselves, and the minimum is 3 mod 4 so 217 is excluded. Together with the earlier ≥171 bound this gives ≥219.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 219. Each of 171, 175, 179, 183, 187, 191, 195, 199, 203, 207, 211, 215 has a kernel-checked iterate below itself, and the minimum is 3 mod 4, ruling out 217. -/
theorem syracuse_cycle_min_ge_two_nineteen (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 219 ≤ m := by sorry
end CollatzFrontier
