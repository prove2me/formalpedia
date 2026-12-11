-- Prove2me | Theorems.hex_a6.hex_0a.Thm_Airr_9CEV3D_binom_zero
-- name    : Airr_9CEV3D.binom_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:49:23.486579+00:00
-- url     : https://prove2.me/theorems/a60a6eff-9304-5a84-bbbf-dc45a7f2b9a5
-- title:
--   Binom zero (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.binom_zero` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L21-L22

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.binom_zero (n : Nat) : binom n 0 = 1 := by sorry
