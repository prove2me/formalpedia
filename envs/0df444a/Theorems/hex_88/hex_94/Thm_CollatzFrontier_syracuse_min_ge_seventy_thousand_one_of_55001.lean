-- Prove2me | Theorems.hex_88.hex_94.Thm_CollatzFrontier_syracuse_min_ge_seventy_thousand_one_of_55001
-- name    : CollatzFrontier.syracuse_min_ge_seventy_thousand_one_of_55001
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T16:22:55.746876+00:00
-- url     : https://prove2.me/theorems/8894099b-beff-52e6-8fdb-ee27673f3147
-- title:
--   Cycle minimum step from 55001 to 70001
-- statement:
--   If m ≥ 55001 is the minimum of a nontrivial Syracuse cycle then m ≥ 70001: a finite kernel decision excludes candidates 3 mod 4 in 55001..70000.
-- source:
--   Finite kernel decision over a bounded interval of candidate minima.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/- If m ≥ 55001 is the minimum of a nontrivial Syracuse cycle then m ≥ 70001: a finite kernel decision excludes candidates 3 mod 4 in 55001..70000. -/
theorem syracuse_min_ge_seventy_thousand_one_of_55001 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hbase : 55001 ≤ m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 70001 ≤ m := by sorry
end CollatzFrontier
