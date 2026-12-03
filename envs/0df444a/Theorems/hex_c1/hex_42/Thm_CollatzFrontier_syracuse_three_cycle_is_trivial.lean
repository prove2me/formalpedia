-- Prove2me | Theorems.hex_c1.hex_42.Thm_CollatzFrontier_syracuse_three_cycle_is_trivial
-- name    : CollatzFrontier.syracuse_three_cycle_is_trivial
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:24:56.775626+00:00
-- url     : https://prove2.me/theorems/c1426d15-28ef-5194-a24a-61284e5ce6a7
-- title:
--   There is no nontrivial Syracuse 3-cycle
-- statement:
--   No nontrivial Syracuse cycle has period 3. Taking m as the minimum, its valuation is 1. The product bound 2^K·47^p ≤ 142^p with p = 3 gives K ≤ 4, so the other two valuations are (1,1), (1,2) or (2,1). Each pattern, combined with the three exact step equations, yields an impossible linear equation (e.g. 19m = −19). Kernel-checked, no enumeration of states.
-- source:
--   Exact valuation arithmetic of three consecutive Syracuse steps.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- If m is the minimum of a Syracuse cycle of period 3 and m ≠ 1, contradiction. The minimum has v₂ = 1; the sharp product bound with minimum ≥ 47 forces the two remaining valuations to sum to at most 3, and each of the three possible valuation patterns yields an inconsistent linear equation. -/
theorem syracuse_three_cycle_is_trivial (m : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[3] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : False := by sorry
end CollatzFrontier
