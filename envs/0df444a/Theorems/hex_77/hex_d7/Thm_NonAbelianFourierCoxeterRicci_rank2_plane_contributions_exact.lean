-- Prove2me | Theorems.hex_77.hex_d7.Thm_NonAbelianFourierCoxeterRicci_rank2_plane_contributions_exact
-- name    : NonAbelianFourierCoxeterRicci.rank2_plane_contributions_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:21.509558+00:00
-- url     : https://prove2.me/theorems/77d7a726-0c8d-560f-ba2c-f8e044f9c48f
-- title:
--   Rank2 plane contributions exact: Theorem 12 (Exact Rank-2 Plane Contributions for `A_2`, `B_2`, and `G_2`):
-- statement:
--   Theorem 12 (Exact Rank-2 Plane Contributions for `A_2`, `B_2`, and `G_2`):
--       Evaluates `planeNum m k / m` in cleared denominators for `A_2` (`2/3`), `B_2` (`1`),
--       and `G_2` (`4/3` and `2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.rank2_plane_contributions_exact` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L147-L154

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.rank2_plane_contributions_exact :
    (planeNum 3 2 = 2) ∧
    (planeNum 4 2 = 4 ∧ planeNum 4 3 = 4) ∧
    (planeNum 6 2 * 3 = 4 * 6 ∧ planeNum 6 3 = 2 * 6) := by sorry
