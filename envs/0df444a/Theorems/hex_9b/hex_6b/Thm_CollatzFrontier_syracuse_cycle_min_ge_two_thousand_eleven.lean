-- Prove2me | Theorems.hex_9b.hex_6b.Thm_CollatzFrontier_syracuse_cycle_min_ge_two_thousand_eleven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_two_thousand_eleven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T03:12:14.930068+00:00
-- url     : https://prove2.me/theorems/9b6b082c-becd-528b-8657-097d94def46f
-- title:
--   A nontrivial cycle minimum is at least 2011
-- statement:
--   All candidates 3 mod 4 from 871 to 2007 have kernel-checked Syracuse trajectories falling below themselves, so the cycle minimum is ≥2011.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 2011: every candidate 3 mod 4 below 2011 has a kernel-checked iterate below itself. -/
theorem syracuse_cycle_min_ge_two_thousand_eleven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 2011 ≤ m := by sorry
end CollatzFrontier
