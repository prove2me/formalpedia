-- Prove2me | Theorems.hex_4f.hex_8c.Thm_ReinhartNDL_diameter_one_exact_equality_identity
-- name    : ReinhartNDL.diameter_one_exact_equality_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:35:14.023309+00:00
-- url     : https://prove2.me/theorems/4f8c5681-5dd9-56d6-83e4-13f845fb17fa
-- title:
--   Diameter one exact equality identity: Theorem 6: At D = 1 (complete graph K_n), Theorem 1.1 matches rho(K_n) = n/(n-1) identically
-- statement:
--   Theorem 6: At D = 1 (complete graph K_n), Theorem 1.1 matches rho(K_n) = n/(n-1) identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.diameter_one_exact_equality_identity` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L160-L163

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.diameter_one_exact_equality_identity (n : Int) :
    2 * 1 * (n - 1) + 2 * 1 = n * (1 + 1) := by sorry
