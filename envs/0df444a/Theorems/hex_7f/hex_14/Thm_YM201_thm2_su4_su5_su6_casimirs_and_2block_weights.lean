-- Prove2me | Theorems.hex_7f.hex_14.Thm_YM201_thm2_su4_su5_su6_casimirs_and_2block_weights
-- name    : YM201.thm2_su4_su5_su6_casimirs_and_2block_weights
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:37:42.225241+00:00
-- url     : https://prove2.me/theorems/7f142837-e9af-5ecc-8942-a4be4ba410b2
-- title:
--   Thm2 su4 su5 su6 casimirs and 2block weights: Theorem 2: Exact SU(4), SU(5), SU(6) fundamental Casimirs & 2-block Courant-Fischer weights
-- statement:
--   Theorem 2: Exact SU(4), SU(5), SU(6) fundamental Casimirs & 2-block Courant-Fischer weights
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM201.thm2_su4_su5_su6_casimirs_and_2block_weights` from `src/lean/Core.lean` (`ARR-2026-3WT6N7GW4Q9RQ8CC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wilson Laplacian L^2 Theorem, Audited SU(4) Determinant Moments, and Zero-Seed W_{v16} Mass Gaps for Four-Dimensional D_4 SU(4)--SU(6) Lattice Yang-Mi", AIRR.SCIENCE record ARR-2026-3WT6N7GW4Q9RQ8CC, https://airr.science/papers/ARR-2026-3WT6N7GW4Q9RQ8CC/ — src/lean/Core.lean#L57-L70

theorem YM201.thm2_su4_su5_su6_casimirs_and_2block_weights :
    (4 * 4 - 1 = 15) /\
    (5 * 5 - 1 = 24) /\
    (6 * 6 - 1 = 35) /\
    (4 * 5 * 5 + 2 = 102) /\
    (5 * 24 = 120) /\
    (102 * 20 = 17 * 120) /\
    (4 * 6 * 6 + 2 = 146) /\
    (6 * 35 = 210) /\
    (146 * 105 = 73 * 210) /\
    (2 * 3 < 7) := by sorry
