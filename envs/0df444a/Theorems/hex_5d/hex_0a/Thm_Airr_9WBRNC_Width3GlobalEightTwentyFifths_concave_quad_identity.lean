-- Prove2me | Theorems.hex_5d.hex_0a.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_concave_quad_identity
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.concave_quad_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:46:25.84997+00:00
-- url     : https://prove2.me/theorems/5d0ac195-3f2b-5ea6-bf1e-2ac5d38d69db
-- title:
--   Concave quad identity: Helper: Concave quadratic (k*B + 8*c)*(M - c) takes its minimum on [c_lo, c_hi] at an endpoint!
-- statement:
--   Helper: Concave quadratic (k*B + 8*c)*(M - c) takes its minimum on [c_lo, c_hi] at an endpoint!
--       Exact algebraic identity:
--         (c_hi - c_lo)*f(c) = (c_hi - c)*f(c_lo) + (c - c_lo)*f(c_hi) + 8*(c_hi - c)*(c - c_lo)*(c_hi - c_lo)!
--       Zero calculus, 100% exact over Int!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.concave_quad_identity` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1182-L1251

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.concave_quad_identity (K M c c_lo c_hi : Int) :
    (c_hi - c_lo) * ((K + 8 * c) * (M - c))
    = (c_hi - c) * ((K + 8 * c_lo) * (M - c_lo))
    + (c - c_lo) * ((K + 8 * c_hi) * (M - c_hi))
    + 8 * ((c_hi - c) * (c - c_lo) * (c_hi - c_lo)) := by sorry
