-- Prove2me | Theorems.hex_6a.hex_65.Thm_CollatzFrontier_syracuse_cycle_state_not_divisible_by_three
-- name    : CollatzFrontier.syracuse_cycle_state_not_divisible_by_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T00:53:40.868326+00:00
-- url     : https://prove2.me/theorems/6a65ec3c-13c6-5e19-ba61-3091f3b98073
-- title:
--   No state of a nontrivial Syracuse cycle is divisible by three
-- statement:
--   No state of a nontrivial Syracuse cycle is divisible by 3. For any n, syracuseStep n is the odd part of 3n+1, i.e. 2^v·syracuseStep n = 3n+1; reducing mod 3 forces syracuseStep n % 3 ≠ 0. Every cycle state is an iterate of syracuseStep, and the state at index 0 equals the state at index p (p > 0), so all states are covered.
-- source:
--   Mod-3 congruence of the odd part of 3n+1, applied cyclically.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- Every state `syracuseStep^[i] m` of a cycle of positive period is not divisible by 3. If `2^v·q = 3n+1` then `q % 3 ≠ 0`; but every cycle state is such a `q`. -/
theorem syracuse_cycle_state_not_divisible_by_three (m p i : ℕ) (hp : 0 < p) (hcyc : syracuseStep^[p] m = m) :
    syracuseStep^[i] m % 3 ≠ 0 := by sorry
end CollatzFrontier
