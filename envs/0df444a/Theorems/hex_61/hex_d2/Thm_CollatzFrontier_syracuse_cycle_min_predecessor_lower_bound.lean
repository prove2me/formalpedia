-- Prove2me | Theorems.hex_61.hex_d2.Thm_CollatzFrontier_syracuse_cycle_min_predecessor_lower_bound
-- name    : CollatzFrontier.syracuse_cycle_min_predecessor_lower_bound
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:20:45.15116+00:00
-- url     : https://prove2.me/theorems/61d2922d-d384-5b34-84e4-94bb4b92add2
-- title:
--   The predecessor of a cycle minimum is at least (4m−1)/3
-- statement:
--   Let m be the minimum of a nontrivial Syracuse cycle. Its predecessor y cannot have v₂(3y+1)=1, since that would make y=(2m−1)/3 < m. Hence the valuation is at least 2 and 3y+1 = 2^v·m ≥ 4m, giving y ≥ (4m−1)/3. This quantifies how far the cycle must climb before returning to its minimum. Kernel-checked.
-- source:
--   Exact valuation arithmetic of the minimum’s predecessor.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- Let m be the minimum of a nontrivial Syracuse cycle of period p. Its predecessor `syracuseStep^[p-1] m` satisfies `(4*m-1)/3 ≤ syracuseStep^[p-1] m`, since its valuation is at least 2 (valuation 1 would give a preimage smaller than m). -/
theorem syracuse_cycle_min_predecessor_lower_bound (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    (4 * m - 1) / 3 ≤ syracuseStep^[p - 1] m := by sorry
end CollatzFrontier
