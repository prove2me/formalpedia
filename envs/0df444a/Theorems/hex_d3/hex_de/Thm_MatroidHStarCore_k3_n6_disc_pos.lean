-- Prove2me | Theorems.hex_d3.hex_de.Thm_MatroidHStarCore_k3_n6_disc_pos
-- name    : MatroidHStarCore.k3_n6_disc_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:32:11.259518+00:00
-- url     : https://prove2.me/theorems/d3de9d72-27d3-5c8b-aed8-66df7648cb07
-- title:
--   K3 n6 disc pos (ARR-2026-74QH2Q65AJ8JKS0W)
-- statement:
--   Formalized theorem `MatroidHStarCore.k3_n6_disc_pos` from **Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids** (`ARR-2026-74QH2Q65AJ8JKS0W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L355-L360

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.k3_n6_disc_pos (lam : Int) : 24 ≤ (14 - lam) ^ 2 - 4 * (34 - 4 * lam) := by sorry
