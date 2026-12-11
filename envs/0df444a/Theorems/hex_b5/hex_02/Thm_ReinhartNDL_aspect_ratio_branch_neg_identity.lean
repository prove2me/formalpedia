-- Prove2me | Theorems.hex_b5.hex_02.Thm_ReinhartNDL_aspect_ratio_branch_neg_identity
-- name    : ReinhartNDL.aspect_ratio_branch_neg_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:36:09.064002+00:00
-- url     : https://prove2.me/theorems/b5023cce-ea58-54a6-ad88-626275bc4f54
-- title:
--   Aspect ratio branch neg identity: Theorem 2: Negative-branch exact sum-of-squares excess identity for Theorem 1.1
-- statement:
--   Theorem 2: Negative-branch exact sum-of-squares excess identity for Theorem 1.1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.aspect_ratio_branch_neg_identity` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L79-L95

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.aspect_ratio_branch_neg_identity (D x z : Int) :
    D * ((D + 1) * ((x + z) * (x + z)) - 2 * (x * x + z * z)) - 4 * D * x * z
      = D * (D - 1) * ((x + z) * (x + z)) := by sorry
