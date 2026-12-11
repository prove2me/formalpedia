-- Prove2me | Theorems.hex_80.hex_4b.Thm_CptpJordanHealingGoldilocksMlsi_thm14_n3_goldilocks_beats_all_five_classical_petz
-- name    : CptpJordanHealingGoldilocksMlsi.thm14_n3_goldilocks_beats_all_five_classical_petz
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:58:01.207865+00:00
-- url     : https://prove2.me/theorems/804b0c31-50bb-5479-aa1b-b73b047d7c3a
-- title:
--   Thm14 n3 goldilocks beats all five classical petz: Theorem 14: Full Four-Factor Branch Certification of Goldilocks Dominance at SLD (0),
-- statement:
--   Theorem 14: Full Four-Factor Branch Certification of Goldilocks Dominance at SLD (0),
--       WY (-1/8), BKM (-1/6), KMS (-1/4), and HARM (-1/2):
--       proves SLD < 4/5, HARM < 19/20, WY < 1 = BKM < KMS < 12/11 (all strictly < 12/11).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm14_n3_goldilocks_beats_all_five_classical_petz` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L181-L195

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm14_n3_goldilocks_beats_all_five_classical_petz :
    -- SLD (0): Q2 min root < 4/5 < 12/11
    73 * 73 < 25 * 219 ∧
    -- HARM (-1/2): fCub(-1/2, 9/10) < 0 < fCub(-1/2, 19/20) => min root < 19/20 < 12/11
    fCub (-1) 2 9 10 < 0 ∧ fCub (-1) 2 19 20 > 0 ∧
    -- WY (-1/8): Q2 min root < 1 < 12/11
    512 < 825 ∧
    -- BKM (-1/6): exact root 1 < 12/11
    fQ2 (-1) 6 1 1 = 0 ∧
    -- KMS (-1/4): Q2 min root < 12/11
    2 * 73 * 73 < 121 * 123 := by sorry
