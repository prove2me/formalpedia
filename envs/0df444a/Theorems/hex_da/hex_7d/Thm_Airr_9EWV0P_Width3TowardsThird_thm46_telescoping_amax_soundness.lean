-- Prove2me | Theorems.hex_da.hex_7d.Thm_Airr_9EWV0P_Width3TowardsThird_thm46_telescoping_amax_soundness
-- name    : Airr_9EWV0P.Width3TowardsThird.thm46_telescoping_amax_soundness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:26:37.520239+00:00
-- url     : https://prove2.me/theorems/da7d7e02-debc-51ea-ac9c-743deb39265d
-- title:
--   Thm46 telescoping amax soundness (ARR-2026-068GXSW5JW9EWV0P)
-- statement:
--   Formalized theorem `Airr_9EWV0P.Width3TowardsThird.thm46_telescoping_amax_soundness` from **Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescoping MTP2 Conservation** (`ARR-2026-068GXSW5JW9EWV0P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L954-L977

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm46_telescoping_amax_soundness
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
