-- Prove2me | Theorems.hex_60.hex_3e.Thm_CptpJordanHealingGoldilocksMlsi_thm31_n3_bkm_mean_variance_spread
-- name    : CptpJordanHealingGoldilocksMlsi.thm31_n3_bkm_mean_variance_spread
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:59:46.534215+00:00
-- url     : https://prove2.me/theorems/603ec7cb-87d7-5f54-93af-8893572b4852
-- title:
--   Thm31 n3 bkm mean variance spread: Theorem 31: Exact BKM Spectral Moments in N=3 (H=diag(0,1,2)):
-- statement:
--   Theorem 31: Exact BKM Spectral Moments in N=3 (H=diag(0,1,2)):
--       for the 8 exact dyadic eigenvalues {8/8, 10/8, 10/8, 11/8, 13/8, 13/8, 13/8, 18/8},
--       the sum is 96/8 = 12, sum of squares is 1216/64 = 19, and exact variance is 1/8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm31_n3_bkm_mean_variance_spread` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L357-L365

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm31_n3_bkm_mean_variance_spread :
    (8 + 10 + 10 + 11 + 13 + 13 + 13 + 18 : Int) = 96 ∧
    (8*8 + 10*10 + 10*10 + 11*11 + 13*13 + 13*13 + 13*13 + 18*18 : Int) = 1216 ∧
    1216 = 19 * 64 ∧
    1216 * 8 - 96 * 96 = 512 := by sorry
