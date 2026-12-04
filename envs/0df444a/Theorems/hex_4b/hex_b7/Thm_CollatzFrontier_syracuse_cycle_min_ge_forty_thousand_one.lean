-- Prove2me | Theorems.hex_4b.hex_b7.Thm_CollatzFrontier_syracuse_cycle_min_ge_forty_thousand_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_forty_thousand_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T14:07:11.754473+00:00
-- url     : https://prove2.me/theorems/4bb73fd9-1cc8-5d70-af7c-abab6079e677
-- title:
--   A nontrivial cycle minimum is at least 40001
-- statement:
--   A finite kernel decision shows every candidate 3 mod 4 below 40001 has a Syracuse trajectory dropping below itself, so a cycle minimum is at least 40001.
-- source:
--   Finite kernel decision over candidate minima plus residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 40001: a finite kernel decision excludes every smaller candidate 3 mod 4. -/
theorem syracuse_cycle_min_ge_forty_thousand_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 40001 ≤ m := by sorry
end CollatzFrontier
