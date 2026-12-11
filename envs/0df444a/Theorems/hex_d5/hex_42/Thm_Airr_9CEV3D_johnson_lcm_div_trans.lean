-- Prove2me | Theorems.hex_d5.hex_42.Thm_Airr_9CEV3D_johnson_lcm_div_trans
-- name    : Airr_9CEV3D.johnson_lcm_div_trans
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:51:51.766332+00:00
-- url     : https://prove2.me/theorems/d5420468-c700-5a21-b41a-6911ee3ad3ea
-- title:
--   Johnson lcm div trans (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.johnson_lcm_div_trans` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L137-L142

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.johnson_lcm_div_trans (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k ∣ johnsonTrans n k ∧ (n - k) ∣ johnsonTrans n k := by sorry
