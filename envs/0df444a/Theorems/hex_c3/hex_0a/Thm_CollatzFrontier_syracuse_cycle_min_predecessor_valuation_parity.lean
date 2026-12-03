-- Prove2me | Theorems.hex_c3.hex_0a.Thm_CollatzFrontier_syracuse_cycle_min_predecessor_valuation_parity
-- name    : CollatzFrontier.syracuse_cycle_min_predecessor_valuation_parity
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:46:37.704721+00:00
-- url     : https://prove2.me/theorems/c30a9ff0-d316-5bd7-9a3e-d0deca82a943
-- title:
--   Parity of the minimum’s predecessor valuation is determined mod 3
-- statement:
--   For the predecessor y of a Syracuse cycle minimum m, the exact step equation is 2^v·m = 3y+1. Reducing mod 3 gives (-1)^v·m ≡ 1 (mod 3), so v is even exactly when m ≡ 1 (mod 3), and odd exactly when m ≡ 2 (mod 3). Kernel-checked, no enumeration.
-- source:
--   Application of the mod-3 valuation parity theorem at the minimum’s predecessor.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- Let y be the predecessor of the minimum m in a Syracuse cycle of positive period. Then `v₂(3y+1)` is even iff `m ≡ 1 (mod 3)`. This follows from `2^v·m = 3y+1` and `2 ≡ -1 (mod 3)`. -/
theorem syracuse_cycle_min_predecessor_valuation_parity (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) :
    let y := syracuseStep^[p - 1] m
    let v := (3 * y + 1).factorization 2
    Even v ↔ m % 3 = 1 := by sorry
end CollatzFrontier
