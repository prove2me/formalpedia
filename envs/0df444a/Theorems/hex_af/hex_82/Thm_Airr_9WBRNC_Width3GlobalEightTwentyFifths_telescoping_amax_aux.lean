-- Prove2me | Theorems.hex_af.hex_82.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_telescoping_amax_aux
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_amax_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:45:10.527066+00:00
-- url     : https://prove2.me/theorems/af82023a-6069-55a0-a9d6-03136a6a885c
-- title:
--   Telescoping amax aux: Theorem 46 (Telescoping Concave-Monotone Grid with Upper Bound A_max):
-- statement:
--   Theorem 46 (Telescoping Concave-Monotone Grid with Upper Bound A_max):
--       When A in [A_min, A_max] (using A = p_{Q'}(a0~, c1) = p_{Q'}(c1, a0~) <= u_c(z'-g1)/z'^2),
--       strengthens Theorem 43 so that:
--         (Top)    A_max < g K  OR  0 < F1 (g K),
--         (Bot-a)  A_min <= g 0 -> F2 (S - g 0),
--         (Bot-b)  A_min <= g K -> F2 (S - A_min),
--         (Step k) for k < K, A_min <= g (k+1) -> g k <= A_max -> F1 (g k) <= 0 -> F2 (S - g (k+1))
--       already imply 0 < F1 A OR F2 (S - A) for EVERY A in [A_min, A_max]!
--       Specializing to K = 0 gives the 1-split A_max theorem (S5-2.2(ii-a));
--       specializing to K = 1 gives the 1-step A_max theorem (S5-2.2(ii-b)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_amax_aux` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L905-L954

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_amax_aux
    (F1 : Int → Int) (F2 : Int → Prop) (A_min A_max S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int)
    (hg : ∀ k, g k ≤ g (k + 1)) :
    ∀ (K : Nat) (A : Int),
      A_min ≤ A → A ≤ A_max → A ≤ g K → F1 A ≤ 0 →
      (A_min ≤ g 0 → F2 (S - g 0)) →
      (A_min ≤ g K → F2 (S - A_min)) →
      (∀ k, k < K → A_min ≤ g (k + 1) → g k ≤ A_max → F1 (g k) ≤ 0 → F2 (S - g (k + 1))) →
      F2 (S - A) := by sorry
