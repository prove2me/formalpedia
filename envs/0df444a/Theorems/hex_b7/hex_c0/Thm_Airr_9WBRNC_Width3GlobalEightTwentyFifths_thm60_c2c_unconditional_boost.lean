-- Prove2me | Theorems.hex_b7.hex_c0.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm60_c2c_unconditional_boost
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm60_c2c_unconditional_boost
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:46:31.825523+00:00
-- url     : https://prove2.me/theorems/b7c0d0ea-81e4-57cb-975d-ef764e3d47f8
-- title:
--   Thm60 c2c unconditional boost: Theorem 60 (Unconditional Guard-Free c2c Boost in Pr(b0~ < a1~)):
-- statement:
--   Theorem 60 (Unconditional Guard-Free c2c Boost in Pr(b0~ < a1~)):
--       If c2c >= zA - b2c_hi - a2c_hi (even if RHS < 0!) and rt >= 0,
--       then 5*rt*(zA - b2c_hi - a2c_hi) <= 5*rt*c2c unconditionally.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm60_c2c_unconditional_boost` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1339-L1345

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm60_c2c_unconditional_boost (rt c2c zA b2c_hi a2c_hi : Int)
    (hrt : 0 ≤ rt) (hc2c : zA - b2c_hi - a2c_hi ≤ c2c) :
    5 * rt * (zA - b2c_hi - a2c_hi) ≤ 5 * rt * c2c := by sorry
