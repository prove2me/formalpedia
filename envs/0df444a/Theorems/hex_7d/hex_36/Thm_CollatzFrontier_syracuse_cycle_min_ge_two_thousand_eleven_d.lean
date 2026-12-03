-- Prove2me | Theorems.hex_7d.hex_36.Thm_CollatzFrontier_syracuse_cycle_min_ge_two_thousand_eleven_d
-- name    : CollatzFrontier.syracuse_cycle_min_ge_two_thousand_eleven_d
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:38:16.135167+00:00
-- url     : https://prove2.me/theorems/7d36a3bc-a312-501d-96f1-e01fd6d792be
-- title:
--   A nontrivial cycle minimum is at least 2011
-- statement:
--   All candidates 3 mod 4 below 2011 have kernel-checked Syracuse trajectories falling below themselves. Kernel-checked.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 2011: all smaller candidates 3 mod 4 have kernel-checked descending iterates. -/
theorem syracuse_cycle_min_ge_two_thousand_eleven_d (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2011 ≤ m := by sorry
end CollatzFrontier
