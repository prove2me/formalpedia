-- Prove2me | Theorems.hex_b7.hex_0f.Thm_Airr_9EWV0P_Width3TowardsThird_fold_zip_nonneg
-- name    : Airr_9EWV0P.Width3TowardsThird.fold_zip_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:26:12.295394+00:00
-- url     : https://prove2.me/theorems/b70fbfaf-a3b1-580c-ac44-d08bbb06a3f5
-- title:
--   Fold zip nonneg (ARR-2026-068GXSW5JW9EWV0P)
-- statement:
--   Formalized theorem `Airr_9EWV0P.Width3TowardsThird.fold_zip_nonneg` from **Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescoping MTP2 Conservation** (`ARR-2026-068GXSW5JW9EWV0P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L583-L598

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.fold_zip_nonneg : ∀ (ws cs : List Int),
    (∀ w ∈ ws, 0 ≤ w) → (∀ c ∈ cs, 0 ≤ c) →
    0 ≤ (List.zipWith (· * ·) ws cs).foldl (· + ·) 0 := by sorry
