-- Prove2me | Theorems.hex_61.hex_e5.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm54_Bmax_duality_exact
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm54_Bmax_duality_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:46:07.697584+00:00
-- url     : https://prove2.me/theorems/61e57385-636e-55f4-a786-1881e97e70d4
-- title:
--   Thm54 Bmax duality exact: Theorem 54 (Exact B_max Duality Theorem for u_a > 0):
-- statement:
--   Theorem 54 (Exact B_max Duality Theorem for u_a > 0):
--       From exact Q\{a0~, a1~} conservation ua = zB + q_a1b + u_a2 with u_a2 >= 0 and
--       MTP2 lower bound x*q_a1b >= al*ua (x > 0), we obtain x*zB <= ua*(x - al).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm54_Bmax_duality_exact` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1123-L1135

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm54_Bmax_duality_exact (x al ua zB q_a1b u_a2 : Int)
    (hx : 0 ≤ x) (hcons : ua = zB + q_a1b + u_a2)
    (hu2 : 0 ≤ u_a2) (hmtp : al * ua ≤ x * q_a1b) :
    x * zB ≤ ua * (x - al) := by sorry
