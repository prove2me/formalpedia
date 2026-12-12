-- Prove2me | Theorems.hex_b5.hex_6d.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm46_telescoping_amax_soundness
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm46_telescoping_amax_soundness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:24.149937+00:00
-- url     : https://prove2.me/theorems/b56dc79a-8293-5403-8dcf-c94d94db165f
-- title:
--   Thm46 telescoping amax soundness (ARR-2026-58BVT92STC9WBRNC)
-- statement:
--   Formalized theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm46_telescoping_amax_soundness` from **Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, and Guard-Free Concavity Endpoints** (`ARR-2026-58BVT92STC9WBRNC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L956-L979

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm46_telescoping_amax_soundness
    (F1 : Int → Int) (F2 : Int → Prop) (A_min A_max S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int) (hg : ∀ k, g k ≤ g (k + 1)) (K : Nat)
    (htop : A_max < g K ∨ 0 < F1 (g K))
    (hba : A_min ≤ g 0 → F2 (S - g 0))
    (hbb : A_min ≤ g K → F2 (S - A_min))
    (hstep : ∀ k, k < K → A_min ≤ g (k + 1) → g k ≤ A_max → F1 (g k) ≤ 0 → F2 (S - g (k + 1)))
    (A : Int) (hmin : A_min ≤ A) (hmax : A ≤ A_max) :
    0 < F1 A ∨ F2 (S - A) := by sorry
