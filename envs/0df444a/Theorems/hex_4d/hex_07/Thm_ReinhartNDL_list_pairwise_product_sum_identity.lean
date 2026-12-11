-- Prove2me | Theorems.hex_4d.hex_07.Thm_ReinhartNDL_list_pairwise_product_sum_identity
-- name    : ReinhartNDL.list_pairwise_product_sum_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:36:14.586784+00:00
-- url     : https://prove2.me/theorems/4d076a3b-a763-598f-b476-4f64e3b5d9ac
-- title:
--   List pairwise product sum identity: Theorem 4: Exact unordered pairwise product identity over arbitrary finite lists:
-- statement:
--   Theorem 4: Exact unordered pairwise product identity over arbitrary finite lists:
--       2 * sum_{i < j} y_i y_j = (sum_i y_i)^2 - sum_i y_i^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.list_pairwise_product_sum_identity` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L142-L151

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.list_pairwise_product_sum_identity (ys : List Int) :
    2 * pairwiseProdSum ys = listSum ys * listSum ys - listSqSum ys := by sorry
