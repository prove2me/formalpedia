-- Prove2me | Theorems.hex_bd.hex_fb.Thm_Nikodym_LowerBound_U_sub_T_le
-- name    : Nikodym.LowerBound.U_sub_T_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:32:41.922055+00:00
-- url     : https://prove2.me/theorems/bdfb5676-6202-5937-a57e-f295b88da119
-- title:
--   Lower Bound: U sub T le
-- statement:
--   Blueprint C02: `U - T ≤ d * q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L94-L103
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/BinomialGap.lean#L94-L103

import Mathlib
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset

theorem Nikodym.LowerBound.U_sub_T_le {d q r : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ q) :
    q * (r - 1) + d * (q - 1) - (r * (q - 1) - 1) ≤ d * q := by sorry
