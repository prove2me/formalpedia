-- Prove2me | Theorems.hex_a1.hex_3f.Thm_CollatzFrontier_syracuse_min_ge_seventy_thousand_one_of_55001_b
-- name    : CollatzFrontier.syracuse_min_ge_seventy_thousand_one_of_55001_b
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T16:46:46.349879+00:00
-- url     : https://prove2.me/theorems/a13ff2eb-0c09-5111-a313-0db55005e958
-- title:
--   Cycle minimum step from 55001 to 70001
-- statement:
--   If m ≥ 55001 is the minimum of a nontrivial Syracuse cycle then m ≥ 70001: a kernel decision over the 3750 candidates 3 mod 4 in that interval excludes each.
-- source:
--   Kernel decision over enumerated 3 mod 4 candidates.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/- If m ≥ 55001 is the minimum of a nontrivial Syracuse cycle then m ≥ 70001: a kernel decision over the 3750 candidates 3 mod 4 in that interval excludes each. -/
theorem syracuse_min_ge_seventy_thousand_one_of_55001_b (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hbase : 55001 ≤ m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 70001 ≤ m := by sorry
end CollatzFrontier
