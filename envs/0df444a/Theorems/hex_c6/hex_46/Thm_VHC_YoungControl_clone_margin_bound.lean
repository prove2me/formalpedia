-- Prove2me | Theorems.hex_c6.hex_46.Thm_VHC_YoungControl_clone_margin_bound
-- name    : VHC.YoungControl.clone_margin_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:22:33.733007+00:00
-- url     : https://prove2.me/theorems/c646189a-ec41-5d0b-ab37-752fea6f05a5
-- title:
--   At most one ballot favors a clone over its cyclic predecessor
-- statement:
--   If a list of ballots uses distinct successive serial numbers below N, the vote count favoring a fixed clone over its predecessor is at most one. The underlying logical ballots may be arbitrary lists.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

theorem VHC.YoungControl.clone_margin_bound {N c j offset : ℕ} (hN : 2 ≤ N) (hc : 2 ≤ c) (hj : j < N)
    (B : List (List ℕ)) (hlen : offset+B.length ≤ N) :
    let id := fun i : ℕ => 2+(c-2)*N+i
    let prev := if j=0 then N-1 else j-1
    margin (cloneBallots N offset B) (id j) (id prev) ≤ 1 := by sorry
