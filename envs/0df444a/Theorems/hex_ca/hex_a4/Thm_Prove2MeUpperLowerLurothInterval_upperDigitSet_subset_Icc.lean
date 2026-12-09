-- Prove2me | Theorems.hex_ca.hex_a4.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_subset_Icc
-- name    : Prove2MeUpperLowerLurothInterval.upperDigitSet_subset_Icc
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:07:40.343178+00:00
-- url     : https://prove2.me/theorems/caa402a3-23db-5a52-8225-7d1cf03f2a0b
-- title:
--   Upper digit set lies in [diameter k, 1]
-- statement:
--   For $k \ge 2$, every Lüroth value with digits $2 \le d_i \le k$ lies in the closed interval $[\mathrm{diameter}(k), 1]$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (upper digit set range)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.upperDigitSet_subset_Icc (k : ℕ) (hk : 2 ≤ k) : upperDigitSet k ⊆ Set.Icc (diameter k) 1 := by sorry
