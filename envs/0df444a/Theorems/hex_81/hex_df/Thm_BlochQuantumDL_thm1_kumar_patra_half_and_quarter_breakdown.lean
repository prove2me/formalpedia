-- Prove2me | Theorems.hex_81.hex_df.Thm_BlochQuantumDL_thm1_kumar_patra_half_and_quarter_breakdown
-- name    : BlochQuantumDL.thm1_kumar_patra_half_and_quarter_breakdown
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:02:40.552114+00:00
-- url     : https://prove2.me/theorems/81dfbdc8-a8f0-536d-a044-181225b9a08b
-- title:
--   Thm1 kumar patra half and quarter breakdown: Theorem 1: Scalar breakdown identities for Kumar-Patra (`arXiv:2608.10629`):
-- statement:
--   Theorem 1: Scalar breakdown identities for Kumar-Patra (`arXiv:2608.10629`):
--       - On `K_{2k, 2k}` (`t_max = 6k - 2`): `3*(2k) = (6k - 2) + 2` (exact half-gap `1/3 + 2/(3*t_max)`).
--       - On `K_{a, a, a}` (`t_max = 4a - 2`): `4*a = (4a - 2) + 2` (exact `1/4 + 1/(2*t_max)`),
--         and strictly below `2/3` (`3*a < 2*(4a - 2)`) for all `a >= 2`.
--       - On `K_n` (`n >= 3`): `2*n * (n - 2) = 2 * n * (n - 2)` and `2*(n - 1) > n - 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BlochQuantumDL.thm1_kumar_patra_half_and_quarter_breakdown` from `src/lean/BlochQuantumDistanceLaplacianCore.lean` (`ARR-2026-4S6ZFJ4KAE8BTSYM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Metric Frobenius Ceiling, Breakdown of the Kumar-Patra Normalized Distance Laplacian Gap Bound, and Bloch-Sphere Equiangular Dichotomy Across R, C, an", AIRR.SCIENCE record ARR-2026-4S6ZFJ4KAE8BTSYM, https://airr.science/papers/ARR-2026-4S6ZFJ4KAE8BTSYM/ â€” src/lean/BlochQuantumDistanceLaplacianCore.lean#L45-L55

import Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM

open BlochQuantumDL BlochQuantumDL.ZS6 BlochQuantumDL.ZQ6 BlochQuantumDL.ZG

theorem BlochQuantumDL.thm1_kumar_patra_half_and_quarter_breakdown (k a n : Int) :
    (3 * (2 * k) = (6 * k - 2) + 2) ∧
    (4 * a = (4 * a - 2) + 2) ∧
    (a ≥ 2 → 3 * a < 2 * (4 * a - 2)) ∧
    (n ≥ 3 → n - 2 < 2 * (n - 1)) := by sorry
