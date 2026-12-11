-- Prove2me | Theorems.hex_69.hex_3e.Thm_Airr_9CEV3D_hamming_zigzag_disjoint_y
-- name    : Airr_9CEV3D.hamming_zigzag_disjoint_y
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:49:57.920892+00:00
-- url     : https://prove2.me/theorems/693e5523-e80c-521f-862e-232eb1110a6a
-- title:
--   Hamming zigzag disjoint y (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.hamming_zigzag_disjoint_y` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L216-L229

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.hamming_zigzag_disjoint_y (q y1 y2 : Nat) (hq : 4 ≤ q) (hy1 : y1 < q) (hy2 : y2 < q)
    (hd : y1 = y2 ∨ y1 + 1 = y2) :
    y1 ≠ (y2 + 2) % q ∧ (y1 + 1) % q ≠ (y2 + 2) % q := by sorry
