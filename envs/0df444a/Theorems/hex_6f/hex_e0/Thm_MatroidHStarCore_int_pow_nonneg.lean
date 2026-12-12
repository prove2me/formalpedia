-- Prove2me | Theorems.hex_6f.hex_e0.Thm_MatroidHStarCore_int_pow_nonneg
-- name    : MatroidHStarCore.int_pow_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:29:54.360278+00:00
-- url     : https://prove2.me/theorems/6fe0ad48-0f5b-5553-b22e-b02c706b7376
-- title:
--   Int pow nonneg (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.int_pow_nonneg` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L26-L31

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.int_pow_nonneg (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by sorry
