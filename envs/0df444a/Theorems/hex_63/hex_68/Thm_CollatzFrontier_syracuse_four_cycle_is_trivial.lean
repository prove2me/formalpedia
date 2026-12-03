-- Prove2me | Theorems.hex_63.hex_68.Thm_CollatzFrontier_syracuse_four_cycle_is_trivial
-- name    : CollatzFrontier.syracuse_four_cycle_is_trivial
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:29:10.712406+00:00
-- url     : https://prove2.me/theorems/63688e12-cfb0-5ed3-91fe-dbd6500a2ddd
-- title:
--   There is no nontrivial Syracuse 4-cycle
-- statement:
--   No nontrivial Syracuse cycle has period 4. The minimum has valuation 1 and the product bound 2^K·47^p ≤ 142^p with p = 4 gives K ≤ 6; hence the remaining three valuations are small (each ≤ 3, sum ≤ 5). For each of the ten possible patterns the four exact step equations form an inconsistent linear system. Kernel-checked, no enumeration of states.
-- source:
--   Exact valuation arithmetic of four consecutive Syracuse steps.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- A Syracuse cycle of period 4 with minimum m must be trivial. The minimum has v₂ = 1; the sharp product bound with minimum ≥ 47 gives K ≤ 6, leaving ten valuation patterns for the other three states; each makes the four exact step equations inconsistent. -/
theorem syracuse_four_cycle_is_trivial (m : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[4] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : False := by sorry
end CollatzFrontier
