-- Prove2me | Theorems.hex_be.hex_6b.Thm_CptpJordanHealingGoldilocksMlsi_thm09_petz_second_order_weights_sum
-- name    : CptpJordanHealingGoldilocksMlsi.thm09_petz_second_order_weights_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:57:28.193085+00:00
-- url     : https://prove2.me/theorems/be6b0fb7-5bfd-53a4-b414-8ca99e374bfd
-- title:
--   Thm09 petz second order weights sum: Theorem 9: Exact normalization of second-order Frechet-Petz coefficients
-- statement:
--   Theorem 9: Exact normalization of second-order Frechet-Petz coefficients
--       alpha(f2) = (1 - 2*f2)/4 and beta(f2) = (1 + 2*f2)/2: 2*alpha + beta = 1 for all f2 = p/q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm09_petz_second_order_weights_sum` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L133-L137

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm09_petz_second_order_weights_sum (p q : Int) :
    2 * (q - 2 * p) + 2 * (q + 2 * p) = 4 * q := by sorry
