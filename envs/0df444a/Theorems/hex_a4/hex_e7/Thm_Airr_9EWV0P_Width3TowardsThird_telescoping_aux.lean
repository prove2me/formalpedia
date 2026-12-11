-- Prove2me | Theorems.hex_a4.hex_e7.Thm_Airr_9EWV0P_Width3TowardsThird_telescoping_aux
-- name    : Airr_9EWV0P.Width3TowardsThird.telescoping_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:25:29.993635+00:00
-- url     : https://prove2.me/theorems/a4e70b1e-af49-5507-be22-d272c08820c5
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
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.telescoping_aux` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L809-L854

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.telescoping_aux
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
