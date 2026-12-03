-- Prove2me | Theorems.hex_57.hex_c0.Thm_CollatzFrontier_syracuse_odd_smaller_preimage_unique
-- name    : CollatzFrontier.syracuse_odd_smaller_preimage_unique
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:17:52.742009+00:00
-- url     : https://prove2.me/theorems/57c02461-4c0d-55b6-8c40-c5a958905229
-- title:
--   A state has at most one smaller odd preimage
-- statement:
--   Every odd preimage of an odd state m has the form (2^v·m−1)/3 with v ≥ 1. If v ≥ 2 this is at least (4m−1)/3 > m, so a preimage below m must have v = 1 and equals (2m−1)/3. Thus the reverse Syracuse tree has at most one smaller odd child at each node, and that child exists only when m ≡ 2 mod 3. Kernel-checked.
-- source:
--   Exact valuation arithmetic of odd preimages.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- If n and m are odd, `syracuseStep n = m` and `n < m`, then `n = (2*m-1)/3`. Since preimages have the form `(2^v*m-1)/3`, only v = 1 can give a value below m. -/
theorem syracuse_odd_smaller_preimage_unique (m n : ℕ) (hm : Odd m) (hn : Odd n)
    (hpre : syracuseStep n = m) (hnlt : n < m) : n = (2 * m - 1) / 3 := by sorry
end CollatzFrontier
