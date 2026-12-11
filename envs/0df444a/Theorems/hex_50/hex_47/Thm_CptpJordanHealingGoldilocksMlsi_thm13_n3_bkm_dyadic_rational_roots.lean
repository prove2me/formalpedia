-- Prove2me | Theorems.hex_50.hex_47.Thm_CptpJordanHealingGoldilocksMlsi_thm13_n3_bkm_dyadic_rational_roots
-- name    : CptpJordanHealingGoldilocksMlsi.thm13_n3_bkm_dyadic_rational_roots
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:57:55.219055+00:00
-- url     : https://prove2.me/theorems/5047a128-03d6-5bf0-91f7-a64d5be52b16
-- title:
--   Thm13 n3 bkm dyadic rational roots: Theorem 13: Exact Dyadic Rational BKM Spectrum in N=3 (H=diag(0,1,2)):
-- statement:
--   Theorem 13: Exact Dyadic Rational BKM Spectrum in N=3 (H=diag(0,1,2)):
--       at f2 = -1/6, ALL 8 eigenvalues across the 4 factors are exact dyadic rationals
--       {1, 5/4, 5/4, 11/8, 13/8, 13/8, 13/8, 9/4}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm13_n3_bkm_dyadic_rational_roots` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L161-L169

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm13_n3_bkm_dyadic_rational_roots :
    fLin (-1) 6 13 8 = 0 ∧
    fQ1 (-1) 6 5 4 = 0 ∧ fQ1 (-1) 6 13 8 = 0 ∧
    fQ2 (-1) 6 1 1 = 0 ∧ fQ2 (-1) 6 11 8 = 0 ∧
    fCub (-1) 6 5 4 = 0 ∧ fCub (-1) 6 13 8 = 0 ∧ fCub (-1) 6 9 4 = 0 := by sorry
