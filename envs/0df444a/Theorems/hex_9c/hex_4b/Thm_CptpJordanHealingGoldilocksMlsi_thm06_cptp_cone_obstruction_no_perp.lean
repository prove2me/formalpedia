-- Prove2me | Theorems.hex_9c.hex_4b.Thm_CptpJordanHealingGoldilocksMlsi_thm06_cptp_cone_obstruction_no_perp
-- name    : CptpJordanHealingGoldilocksMlsi.thm06_cptp_cone_obstruction_no_perp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:57:02.67117+00:00
-- url     : https://prove2.me/theorems/9c4b978d-3a6d-50d2-b31c-aa15c5837e98
-- title:
--   Thm06 cptp cone obstruction no perp: Theorem 6: CPTP Cone Obstruction without orthogonal-subspace depolarizing (wp = 0):
-- statement:
--   Theorem 6: CPTP Cone Obstruction without orthogonal-subspace depolarizing (wp = 0):
--       for every N >= 3, g > 0, and ANY dephasing weight wd2, H_inf(V_rad) > H_inf(V_perp0) strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm06_cptp_cone_obstruction_no_perp` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L106-L113

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm06_cptp_cone_obstruction_no_perp (N g : Int) (hN : N ≥ 3) (hg : g > 0) :
    hInfRad4 N g - hInfPerp4 N g 0 = 2 * (N - 1) * g ∧ hInfRad4 N g > hInfPerp4 N g 0 := by sorry
