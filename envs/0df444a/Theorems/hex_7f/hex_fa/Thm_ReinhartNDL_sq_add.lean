-- Prove2me | Theorems.hex_7f.hex_fa.Thm_ReinhartNDL_sq_add
-- name    : ReinhartNDL.sq_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:34:29.014204+00:00
-- url     : https://prove2.me/theorems/7ffa453c-7c47-527a-8018-76a63257843b
-- title:
--   Sq add: Helper: (x + y)^2 = x^2 + 2*x*y + y^2 over Int
-- statement:
--   Helper: (x + y)^2 = x^2 + 2*x*y + y^2 over Int.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.sq_add` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L34-L37

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by sorry
