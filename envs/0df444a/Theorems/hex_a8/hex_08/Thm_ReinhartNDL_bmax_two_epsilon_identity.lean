-- Prove2me | Theorems.hex_a8.hex_08.Thm_ReinhartNDL_bmax_two_epsilon_identity
-- name    : ReinhartNDL.bmax_two_epsilon_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:35:39.197298+00:00
-- url     : https://prove2.me/theorems/a808e39d-8b60-5982-bc73-e95007b1f10c
-- title:
--   Bmax two epsilon identity: Theorem 13: Exact 2*eps upper bound on 1 - (1 - eps) * b_max (cleared denominators:
-- statement:
--   Theorem 13: Exact 2*eps upper bound on 1 - (1 - eps) * b_max (cleared denominators:
--       if (q - e) * (q - b) <= e * q, then q^2 - (q - e) * b <= 2 * e * q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.bmax_two_epsilon_identity` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L532-L540

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.bmax_two_epsilon_identity (q e b : Int)
    (h : (q - e) * (q - b) ≤ e * q) :
    q * q - (q - e) * b ≤ 2 * (e * q) := by sorry
