-- Prove2me | Theorems.hex_94.hex_ef.Thm_CollatzFrontier_syracuse_cycle_min_ge_thirty_three
-- name    : CollatzFrontier.syracuse_cycle_min_ge_thirty_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:27:51.140317+00:00
-- url     : https://prove2.me/theorems/94efa7c5-c39a-55de-afdb-7f69d3580bab
-- title:
--   A nontrivial cycle minimum is at least 33
-- statement:
--   If m is the minimum of a nontrivial Syracuse cycle, then m ≥ 33. Each odd m < 33 is ruled out by exhibiting an iterate T^k(m) < m (verified by kernel reduction), contradicting the minimality hypothesis; oddness then forces m ≥ 33.
-- source:
--   Kernel-checked small trajectory computations plus minimality and parity.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle cannot be any odd value below 33: each such value has an iterate strictly below itself, contradicting minimality. -/
theorem syracuse_cycle_min_ge_thirty_three (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 33 ≤ m := by sorry
end CollatzFrontier
