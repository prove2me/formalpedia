-- Prove2me | Theorems.hex_d8.hex_8a.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_ge_three
-- name    : Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_ge_three
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:16:30.885131+00:00
-- url     : https://prove2.me/theorems/d88a3c4b-e406-57a6-99d1-97dcb257f9bd
-- title:
--   Reverse inclusion for k >= 3
-- statement:
--   For $k \ge 3$, every real number in $(\mathrm{diameter}(k), 1 + \mathrm{diameter}(k)]$ lies in $\mathrm{upperDigitSet}(k) + \mathrm{lowerDigitSet}(k)$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (case k >= 3)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_ge_three (k : ℕ) (hk : 3 ≤ k) : Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by sorry
