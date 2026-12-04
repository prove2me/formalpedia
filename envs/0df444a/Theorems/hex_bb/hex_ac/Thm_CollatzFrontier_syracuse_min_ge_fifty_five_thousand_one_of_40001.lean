-- Prove2me | Theorems.hex_bb.hex_ac.Thm_CollatzFrontier_syracuse_min_ge_fifty_five_thousand_one_of_40001
-- name    : CollatzFrontier.syracuse_min_ge_fifty_five_thousand_one_of_40001
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T16:09:56.60926+00:00
-- url     : https://prove2.me/theorems/bbac1e1e-f794-51c7-872f-eaf33c075e16
-- title:
--   Cycle minimum step from 40001 to 55001
-- statement:
--   If m ≥ 40001 is the minimum of a nontrivial Syracuse cycle then m ≥ 55001: a finite kernel decision excludes candidates 3 mod 4 in 40001..55000.
-- source:
--   Finite kernel decision over a bounded interval of candidate minima.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/- If m ≥ 40001 is the minimum of a nontrivial Syracuse cycle then m ≥ 55001: a finite kernel decision excludes candidates 3 mod 4 in 40001..55000. -/
theorem syracuse_min_ge_fifty_five_thousand_one_of_40001 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hbase : 40001 ≤ m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 55001 ≤ m := by sorry
end CollatzFrontier
