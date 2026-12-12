-- Prove2me | Theorems.hex_c9.hex_c8.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_telescoping_aux
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:44:52.446117+00:00
-- url     : https://prove2.me/theorems/c9c8bfcf-a58d-5722-9af2-c833ebb5d34e
-- title:
--   Telescoping aux: Theorem 43 (Telescoping Concave-Monotone Grid Soundness, Induction on K):
-- statement:
--   Theorem 43 (Telescoping Concave-Monotone Grid Soundness, Induction on K):
--       For any monotone F1 : Int -> Int, any endpoint-concave property F2 : Int -> Prop,
--       and any grid g : Nat -> Int with g 0 <= g 1 <= ... <= g K:
--       if (Top) 0 < F1 (g K), (Bot-a) A_min <= g 0 -> F2 (S - g 0),
--       (Bot-b) A_min <= g K -> F2 (S - A_min), and
--       (Step k) for all k < K, A_min <= g (k+1) -> F1 (g k) <= 0 -> F2 (S - g (k+1)),
--       then for EVERY A in [A_min, S], either 0 < F1 A or F2 (S - A)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_aux` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L811-L856

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.telescoping_aux
    (F1 : Int → Int) (F2 : Int → Prop) (A_min S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int)
    (hg : ∀ k, g k ≤ g (k + 1)) :
    ∀ (K : Nat) (A : Int),
      A_min ≤ A → A ≤ g K → F1 A ≤ 0 →
      (A_min ≤ g 0 → F2 (S - g 0)) →
      (A_min ≤ g K → F2 (S - A_min)) →
      (∀ k, k < K → A_min ≤ g (k + 1) → F1 (g k) ≤ 0 → F2 (S - g (k + 1))) →
      F2 (S - A) := by sorry
