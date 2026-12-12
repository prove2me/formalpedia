-- Prove2me | Theorems.hex_92.hex_78.Thm_MatroidHStarCore_i3_step_k4_lower
-- name    : MatroidHStarCore.i3_step_k4_lower
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:47.472878+00:00
-- url     : https://prove2.me/theorems/92782380-afaa-546f-9461-b033cbd321f2
-- title:
--   I3 step k4 lower: Exact integer certification that on `I_3 = [1, inf)` for `k = 4, n >= 59`,
-- statement:
--   Exact integer certification that on `I_3 = [1, inf)` for `k = 4, n >= 59`,
--       every lower-term binomial ratio squared is strictly below `1 + d_hi`:
--       `3*(n+1)^2 < 5*(n)^2` (`r=1, d=2/3`) and `(n+1)^2 < 2*(n-2)^2` (`r <= 3, d=1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.i3_step_k4_lower` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L729-L749

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.i3_step_k4_lower (n : Nat) (hn : 59 ≤ n) :
    3 * (n + 1) ^ 2 < 5 * n ^ 2 ∧ (n + 1) ^ 2 < 2 * (n - 2) ^ 2 := by sorry
