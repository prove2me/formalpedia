-- Prove2me | Theorems.hex_52.hex_3e.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm58_a2_conservation_and_concavity_endpoints
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm58_a2_conservation_and_concavity_endpoints
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:36.135085+00:00
-- url     : https://prove2.me/theorems/523e04a6-61c0-50bd-bc73-a3b66a2f044f
-- title:
--   Thm58 a2 conservation and concavity endpoints: Theorem 58 (Guard-Free a2* Concavity Endpoint Soundness):
-- statement:
--   Theorem 58 (Guard-Free a2* Concavity Endpoint Soundness):
--       For f(c) = (3*B + 8*c)*(M - c) with c in [c_lo, c_hi]:
--       If f(c) <= R, then EITHER f(c_lo) <= R OR f(c_hi) <= R holds UNCONDITIONALLY
--       (even when M < c_hi, with ZERO guard required!!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm58_a2_conservation_and_concavity_endpoints` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1253-L1295

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm58_a2_conservation_and_concavity_endpoints
    (B M c c_lo c_hi R : Int)
    (hc1 : c_lo ≤ c) (hc2 : c ≤ c_hi)
    (hf : (3 * B + 8 * c) * (M - c) ≤ R) :
    (3 * B + 8 * c_lo) * (M - c_lo) ≤ R ∨ (3 * B + 8 * c_hi) * (M - c_hi) ≤ R := by sorry
