-- Prove2me | Theorems.hex_85.hex_84.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm56_telescoping_ua2_boost
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm56_telescoping_ua2_boost
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:30.152962+00:00
-- url     : https://prove2.me/theorems/85843106-7ced-5ee1-95ea-72f220cb0807
-- title:
--   Thm56 telescoping ua2 boost: Theorem 56 (Telescoping u_a2 Boost Identity in Pr(b0~ < c1)):
-- statement:
--   Theorem 56 (Telescoping u_a2 Boost Identity in Pr(b0~ < c1)):
--       Exact dual of Theorem 55 for Q\{a0~, a1~}:
--       x*(x*q_a1b + al*u_a2) >= al*(ua*(2*x - al) - x*zB).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm56_telescoping_ua2_boost` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1165-L1172

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm56_telescoping_ua2_boost (x al ua zB q_a1b u_a2 : Int)
    (hcons : ua = zB + q_a1b + u_a2)
    (halx : al ≤ x) (hmtp : al * ua ≤ x * q_a1b) :
    al * (ua * (2 * x - al) - x * zB) ≤ x * (x * q_a1b + al * u_a2) := by sorry
