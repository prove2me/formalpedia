-- Prove2me | Theorems.hex_c4.hex_10.Thm_Nikodym_LowerBound_choose_T_le
-- name    : Nikodym.LowerBound.choose_T_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:33:22.514939+00:00
-- url     : https://prove2.me/theorems/c4105ded-2a80-5863-91bd-65a1a35c6158
-- title:
--   Lower Bound: choose T le
-- statement:
--   Blueprint C02: `Nat.choose (T + k) k ≤ q ^ k * Nat.choose (r + k - 1) k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L226-L259
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L226-L259

import Mathlib
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset

theorem Nikodym.LowerBound.choose_T_le {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r)
    (_hrq : r ≤ q) {k : ℕ} (_hk : 1 ≤ k) (_hkd : k ≤ d) :
    (r * (q - 1) - 1 + k).choose k ≤ q ^ k * (r + k - 1).choose k := by sorry
