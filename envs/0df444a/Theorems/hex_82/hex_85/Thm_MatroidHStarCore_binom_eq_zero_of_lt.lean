-- Prove2me | Theorems.hex_82.hex_85.Thm_MatroidHStarCore_binom_eq_zero_of_lt
-- name    : MatroidHStarCore.binom_eq_zero_of_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:30:06.233696+00:00
-- url     : https://prove2.me/theorems/8285939c-dba4-5893-a53d-40a4cbeb48cc
-- title:
--   Binom eq zero of lt (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.binom_eq_zero_of_lt` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L47-L52

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.binom_eq_zero_of_lt : ∀ (m j : Nat), m < j → binom m j = 0 := by sorry
