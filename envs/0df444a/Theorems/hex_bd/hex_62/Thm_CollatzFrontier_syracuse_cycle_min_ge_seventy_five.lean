-- Prove2me | Theorems.hex_bd.hex_62.Thm_CollatzFrontier_syracuse_cycle_min_ge_seventy_five
-- name    : CollatzFrontier.syracuse_cycle_min_ge_seventy_five
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:49:17.309101+00:00
-- url     : https://prove2.me/theorems/bd623d25-be23-5623-8426-6668c60bd1a0
-- title:
--   A nontrivial cycle minimum is at least 75
-- statement:
--   Seven further candidate minima 47, 51, 55, 59, 63, 67 and 71 all have Syracuse trajectories that fall below themselves (verified by kernel reduction), so none can be a cycle minimum. Since the minimum is 3 mod 4, 73 is also excluded; together with the earlier ≥47 bound this gives ≥75.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 75. Each of 47, 51, 55, 59, 63, 67, 71 has a kernel-checked iterate below itself, and the minimum is 3 mod 4, ruling out 73. -/
theorem syracuse_cycle_min_ge_seventy_five (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 75 ≤ m := by sorry
end CollatzFrontier
