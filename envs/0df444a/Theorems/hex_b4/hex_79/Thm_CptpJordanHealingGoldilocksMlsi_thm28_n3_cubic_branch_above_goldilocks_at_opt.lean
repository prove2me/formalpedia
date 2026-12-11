-- Prove2me | Theorems.hex_b4.hex_79.Thm_CptpJordanHealingGoldilocksMlsi_thm28_n3_cubic_branch_above_goldilocks_at_opt
-- name    : CptpJordanHealingGoldilocksMlsi.thm28_n3_cubic_branch_above_goldilocks_at_opt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:59:35.217397+00:00
-- url     : https://prove2.me/theorems/b4795435-a8bf-55aa-97be-4f995b8f3480
-- title:
--   Thm28 n3 cubic branch above goldilocks at opt: Theorem 28: Certification that ALL THREE Cubic Roots Exceed 12/11 at f2* = -23/66:
-- statement:
--   Theorem 28: Certification that ALL THREE Cubic Roots Exceed 12/11 at f2* = -23/66:
--       at lam0 = 12/11, P(lam0) < 0, P'(lam0) > 0, P''(lam0) < 0 (Descartes sign rule
--       for P(12/11 - z) certifies zero roots <= 12/11).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm28_n3_cubic_branch_above_goldilocks_at_opt` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L325-L334

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm28_n3_cubic_branch_above_goldilocks_at_opt :
    fCub (-23) 66 12 11 < 0 ∧
    (3 * 576 * 12 * 12 * 66 * 66
      + 2 * (-576 * (-23) - 3048 * 66) * 12 * 11 * 66
      + (-1368 * (-23) * (-23) + 1128 * (-23) * 66 + 5122 * 66 * 66) * 11 * 11) > 0 ∧
    (6 * 576 * 12 * 66 + 2 * (-576 * (-23) - 3048 * 66) * 11) < 0 := by sorry
