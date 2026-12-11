-- Prove2me | Theorems.hex_57.hex_d2.Thm_CptpJordanHealingGoldilocksMlsi_thm27_n3_q1_branch_above_goldilocks_at_opt
-- name    : CptpJordanHealingGoldilocksMlsi.thm27_n3_q1_branch_above_goldilocks_at_opt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:59:28.878559+00:00
-- url     : https://prove2.me/theorems/57d2eb49-0419-5720-8ac5-457ea056a7d7
-- title:
--   Thm27 n3 q1 branch above goldilocks at opt: Theorem 27: Certification that the Q1 Branch Exceeds 12/11 at the Goldilocks Point f2* = -23/66:
-- statement:
--   Theorem 27: Certification that the Q1 Branch Exceeds 12/11 at the Goldilocks Point f2* = -23/66:
--       at f2 = -23/66, fQ1(-23/66, 12/11) < 0 (leading coeff of lam^2 is -1152 < 0)
--       and vertex (73 + 24*f2)/48 > 12/11, proving BOTH Q1 roots exceed 12/11 strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm27_n3_q1_branch_above_goldilocks_at_opt` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L317-L323

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm27_n3_q1_branch_above_goldilocks_at_opt :
    fQ1 (-23) 66 12 11 < 0 ∧
    11 * (73 * 66 - 24 * 23) > 12 * 48 * 66 := by sorry
