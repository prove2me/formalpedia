-- Prove2me | Theorems.hex_61.hex_19.Thm_Airr_9CEV3D_johnson_n_tr_eq_k_nk_N
-- name    : Airr_9CEV3D.johnson_n_tr_eq_k_nk_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:51:46.443981+00:00
-- url     : https://prove2.me/theorems/61195dd2-5a11-5731-8b5f-d96cea9e964e
-- title:
--   Johnson n tr eq k nk N (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.johnson_n_tr_eq_k_nk_N` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L159-L170

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.johnson_n_tr_eq_k_nk_N (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k * (n - k) * binom n k = n * johnsonTrans n k := by sorry
