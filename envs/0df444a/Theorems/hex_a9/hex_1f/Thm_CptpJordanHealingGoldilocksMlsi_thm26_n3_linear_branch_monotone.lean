-- Prove2me | Theorems.hex_a9.hex_1f.Thm_CptpJordanHealingGoldilocksMlsi_thm26_n3_linear_branch_monotone
-- name    : CptpJordanHealingGoldilocksMlsi.thm26_n3_linear_branch_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:59:23.121051+00:00
-- url     : https://prove2.me/theorems/a91f3aa6-1385-5e7d-8184-13da9db59c79
-- title:
--   Thm26 n3 linear branch monotone: Theorem 26: Non-Minimality of the Linear Branch for All Petz Metrics (f2 <= 0):
-- statement:
--   Theorem 26: Non-Minimality of the Linear Branch for All Petz Metrics (f2 <= 0):
--       lambda_lin(f2) = 35/24 - f2 >= 35/24 > 12/11 strictly for all f2 = p/q <= 0 (q > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm26_n3_linear_branch_monotone` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L311-L315

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm26_n3_linear_branch_monotone (p q : Int) (hq : q > 0) (hp : p ≤ 0) :
    11 * (35 * q - 24 * p) > 12 * 24 * q := by sorry
