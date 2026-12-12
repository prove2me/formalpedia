-- Prove2me | Theorems.hex_78.hex_82.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm15_s1_book_exact_third
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm15_s1_book_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:44:32.562246+00:00
-- url     : https://prove2.me/theorems/78824c4a-5004-58bf-be6c-c4dd4667b8e7
-- title:
--   Thm15 s1 book exact third: Theorem 15 (S1 Book Identity — 1-Line Exact 1/3 Proof when u_c = 0 and u_{c1}* = 0!):
-- statement:
--   Theorem 15 (S1 Book Identity — 1-Line Exact 1/3 Proof when u_c = 0 and u_{c1}* = 0!):
--       If x+y+z = S, v1 + qbc <= y, w1 + qbc = z, t <= qbc, y + qbc <= d, and x - v1 + w1 - 2t <= d,
--       then 3*d >= S (i.e. delta >= 1/3 unconditionally!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm15_s1_book_exact_third` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L245-L255

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm15_s1_book_exact_third (S x y z v1 w1 qbc t d : Int)
    (hsum : x + y + z = S)
    (hv : v1 + qbc ≤ y)
    (hw : w1 + qbc = z)
    (ht : t ≤ qbc)
    (hA : y + qbc ≤ d)
    (hC : x - v1 + w1 - 2 * t ≤ d) :
    S ≤ 3 * d := by sorry
