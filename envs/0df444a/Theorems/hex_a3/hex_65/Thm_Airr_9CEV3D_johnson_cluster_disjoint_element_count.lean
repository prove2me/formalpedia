-- Prove2me | Theorems.hex_a3.hex_65.Thm_Airr_9CEV3D_johnson_cluster_disjoint_element_count
-- name    : Airr_9CEV3D.johnson_cluster_disjoint_element_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:50:29.270054+00:00
-- url     : https://prove2.me/theorems/a36541b6-87e5-5677-96cb-6c6dbea4840a
-- title:
--   Johnson cluster disjoint element count (ARR-2026-26MNEPZYN69CEV3D)
-- statement:
--   Formalized theorem `Airr_9CEV3D.johnson_cluster_disjoint_element_count` from **Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes** (`ARR-2026-26MNEPZYN69CEV3D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchemeDistanceSNFCore.lean` (`ARR-2026-26MNEPZYN69CEV3D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance and Distance Laplacian Smith Normal Forms and q-Deformed Eigenvalue Non-Vanishing Across Johnson, Hamming, and Grassmann Schemes", AIRR.SCIENCE record ARR-2026-26MNEPZYN69CEV3D, https://airr.science/papers/ARR-2026-26MNEPZYN69CEV3D/ — src/lean/SchemeDistanceSNFCore.lean#L247-L249

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem Airr_9CEV3D.johnson_cluster_disjoint_element_count (n k : Nat) (hk : 3 ≤ k) (hn : 2 * k ≤ n) :
    n - k - 1 ≥ k - 1 := by sorry
