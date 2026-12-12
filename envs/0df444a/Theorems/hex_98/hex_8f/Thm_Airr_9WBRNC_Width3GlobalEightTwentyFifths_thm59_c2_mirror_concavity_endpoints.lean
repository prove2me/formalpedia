-- Prove2me | Theorems.hex_98.hex_8f.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm59_c2_mirror_concavity_endpoints
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm59_c2_mirror_concavity_endpoints
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:41.970039+00:00
-- url     : https://prove2.me/theorems/988f92d3-749e-5426-aa7c-ef957e045660
-- title:
--   Thm59 c2 mirror concavity endpoints: Theorem 59 (Guard-Free Mirror c2 Concavity Endpoint Soundness):
-- statement:
--   Theorem 59 (Guard-Free Mirror c2 Concavity Endpoint Soundness):
--       For g(a) = (5*A + 8*a)*(M - a) with a in [a_lo, a_hi]:
--       If g(a) <= R, then EITHER g(a_lo) <= R OR g(a_hi) <= R holds UNCONDITIONALLY!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm59_c2_mirror_concavity_endpoints` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1297-L1337

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm59_c2_mirror_concavity_endpoints
    (A M a a_lo a_hi R : Int)
    (ha1 : a_lo ≤ a) (ha2 : a ≤ a_hi)
    (hg : (5 * A + 8 * a) * (M - a) ≤ R) :
    (5 * A + 8 * a_lo) * (M - a_lo) ≤ R ∨ (5 * A + 8 * a_hi) * (M - a_hi) ≤ R := by sorry
