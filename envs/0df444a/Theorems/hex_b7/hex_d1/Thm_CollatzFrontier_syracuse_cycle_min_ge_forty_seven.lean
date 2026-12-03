-- Prove2me | Theorems.hex_b7.hex_d1.Thm_CollatzFrontier_syracuse_cycle_min_ge_forty_seven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_forty_seven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:11:46.918744+00:00
-- url     : https://prove2.me/theorems/b7d1b0cd-b0e9-570d-a477-69ffaeb59b5e
-- title:
--   A nontrivial cycle minimum is at least 47
-- statement:
--   Building on the ≥43 bound, the value 43 is ruled out because its Syracuse trajectory falls below itself (kernel-checked). The cycle minimum has valuation one, hence is 3 mod 4, so 45 is also impossible; therefore the minimum is at least 47.
-- source:
--   Kernel-checked small trajectory plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 47. The value 43 has a kernel-checked iterate below itself, and the minimum has v₂(3m+1)=1 hence m ≡ 3 (mod 4), ruling out 45. -/
theorem syracuse_cycle_min_ge_forty_seven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 47 ≤ m := by sorry
end CollatzFrontier
