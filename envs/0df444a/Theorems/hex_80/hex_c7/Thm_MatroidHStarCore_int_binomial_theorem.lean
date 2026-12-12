-- Prove2me | Theorems.hex_80.hex_c7.Thm_MatroidHStarCore_int_binomial_theorem
-- name    : MatroidHStarCore.int_binomial_theorem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:32:17.244422+00:00
-- url     : https://prove2.me/theorems/80c73e32-1893-503f-8eca-35249f6c0b33
-- title:
--   Int binomial theorem: Binomial theorem over `Int`: `(x + y)^m = sum_{r=0}^m binom(m, r) * x^r * y^(m - r)`
-- statement:
--   Binomial theorem over `Int`: `(x + y)^m = sum_{r=0}^m binom(m, r) * x^r * y^(m - r)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.int_binomial_theorem` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L493-L550

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.int_binomial_theorem (m : Nat) (x y : Int) :
    (x + y) ^ m = sumRange (m + 1) (fun r => (binom m r : Int) * x ^ r * y ^ (m - r)) := by sorry
