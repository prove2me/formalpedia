-- Prove2me | Theorems.hex_cb.hex_0b.Thm_CollatzFrontier_syracuse_cycle_min_ge_fifteen_thousand_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_fifteen_thousand_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T10:21:19.028148+00:00
-- url     : https://prove2.me/theorems/cb0b2fe2-b9c7-5c46-bb84-44fdcbe7e8f2
-- title:
--   A nontrivial cycle minimum is at least 15001
-- statement:
--   One finite kernel decision shows every candidate 3 mod 4 below 15001 has a Syracuse trajectory dropping below itself, so a cycle minimum is at least 15001.
-- source:
--   Finite kernel decision over candidate minima plus residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 15001: a finite kernel decision excludes every smaller candidate 3 mod 4. -/
theorem syracuse_cycle_min_ge_fifteen_thousand_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 15001 ≤ m := by sorry
end CollatzFrontier
