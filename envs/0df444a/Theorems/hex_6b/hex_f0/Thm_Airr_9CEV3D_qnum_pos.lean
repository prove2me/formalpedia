-- Prove2me | Theorems.hex_6b.hex_f0.Thm_Airr_9CEV3D_qnum_pos
-- name    : Airr_9CEV3D.qnum_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:50:41.062695+00:00
-- url     : https://prove2.me/theorems/6bf0dd7a-2117-51f8-bb1b-ec0a10c5ee03
-- title:
--   Qnum pos (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.qnum_pos` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L271-L276

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.qnum_pos (q m : Nat) (hm : 1 ≤ m) : 1 ≤ qnum q m := by sorry
