-- Prove2me | Theorems.hex_7c.hex_ab.Thm_N4Code_sum_ite_eq_lt
-- name    : N4Code.sum_ite_eq_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:55:37.472163+00:00
-- url     : https://prove2.me/theorems/7cab7bb3-e03b-5959-b930-e0bf21b96271
-- title:
--   N4 Code: sum ite eq lt
-- statement:
--   Summing `[X = i]` over `i < d` gives `[X < d]` (the indicator identity
--   behind replacing the distance-equals-`i` filter by a distance-below-`d`
--   filter).  Here `d ≥ 1`, so `Icc 0 (d-1)` is exactly `range d`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1107-L1129
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1107-L1129

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.sum_ite_eq_lt {d B X : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ Finset.Icc 0 (d - 1), if X = i then B else 0) = if X < d then B else 0 := by sorry
