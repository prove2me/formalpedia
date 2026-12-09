-- Prove2me | Theorems.hex_d9.hex_ee.Thm_Prove2MeUpperLowerLurothInterval_lowerDigitSet_subset_Ioc
-- name    : Prove2MeUpperLowerLurothInterval.lowerDigitSet_subset_Ioc
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:07:39.62285+00:00
-- url     : https://prove2.me/theorems/d9eec5e9-072e-533e-a577-dde3d1f568ce
-- title:
--   Lower digit set lies in (0, diameter k]
-- statement:
--   For $k \ge 2$, every Lüroth value with digits $d_i \ge k$ lies in the half-open interval $(0, \mathrm{diameter}(k)]$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (lower digit set range)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.lowerDigitSet_subset_Ioc (k : ℕ) (hk : 2 ≤ k) : lowerDigitSet k ⊆ Set.Ioc 0 (diameter k) := by sorry
