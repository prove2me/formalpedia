-- Prove2me | Theorems.hex_8f.hex_11.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm62_s1_uc1_be2_bijection
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm62_s1_uc1_be2_bijection
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:46:43.140809+00:00
-- url     : https://prove2.me/theorems/8f11a2ce-2eb6-5e2b-8fa8-66e47b3cce8d
-- title:
--   Thm62 s1 uc1 be2 bijection: Theorem 62 (S1 Order-Ideal Bijection uc1 + be2 <= uc):
-- statement:
--   Theorem 62 (S1 Order-Ideal Bijection uc1 + be2 <= uc):
--       From uc = uc1 + q_c1b + uc2 with uc2 >= 0 and q_c1b >= be2 (since p(c0,c1,b0) >= p(c0,c1,b0,a0) = be2),
--       we obtain uc1 + be2 <= uc.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm62_s1_uc1_be2_bijection` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1364-L1370

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm62_s1_uc1_be2_bijection (uc uc1 q_c1b uc2 be2 : Int)
    (hcons : uc = uc1 + q_c1b + uc2) (hu2 : 0 ≤ uc2) (hbij : be2 ≤ q_c1b) :
    uc1 + be2 ≤ uc := by sorry
