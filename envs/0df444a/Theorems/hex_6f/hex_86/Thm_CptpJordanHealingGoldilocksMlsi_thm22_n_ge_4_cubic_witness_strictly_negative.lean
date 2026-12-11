-- Prove2me | Theorems.hex_6f.hex_86.Thm_CptpJordanHealingGoldilocksMlsi_thm22_n_ge_4_cubic_witness_strictly_negative
-- name    : CptpJordanHealingGoldilocksMlsi.thm22_n_ge_4_cubic_witness_strictly_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:58:59.461158+00:00
-- url     : https://prove2.me/theorems/6f865440-452a-5a47-b82c-186e96cc1e7c
-- title:
--   Thm22 n ge 4 cubic witness strictly negative: Theorem 22: Universal N >= 4 Cubic Witness Sign Separation:
-- statement:
--   Theorem 22: Universal N >= 4 Cubic Witness Sign Separation:
--       the cubic coefficient numerator M^3 * (M - 2) in D(U_M || q_eps) - D(q_eps || U_M)
--       vanishes identically at M = 2 (N = 3) and is >= 27 > 0 for EVERY M >= 3 (N >= 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm22_n_ge_4_cubic_witness_strictly_negative` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L267-L284

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm22_n_ge_4_cubic_witness_strictly_negative (M : Int) :
    ((M = 2) → M * M * M * (M - 2) = 0) ∧
    ((M ≥ 3) → M * M * M * (M - 2) ≥ 27) := by sorry
