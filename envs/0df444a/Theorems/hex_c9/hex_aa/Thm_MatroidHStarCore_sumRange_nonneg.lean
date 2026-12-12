-- Prove2me | Theorems.hex_c9.hex_aa.Thm_MatroidHStarCore_sumRange_nonneg
-- name    : MatroidHStarCore.sumRange_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:30:54.828542+00:00
-- url     : https://prove2.me/theorems/c9aa5742-0b22-5806-9635-f13e1d79d119
-- title:
--   Sum Range nonneg (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.sumRange_nonneg` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L450-L458

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.sumRange_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRange n f := by sorry
