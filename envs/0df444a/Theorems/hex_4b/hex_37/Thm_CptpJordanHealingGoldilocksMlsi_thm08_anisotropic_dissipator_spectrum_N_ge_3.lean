-- Prove2me | Theorems.hex_4b.hex_37.Thm_CptpJordanHealingGoldilocksMlsi_thm08_anisotropic_dissipator_spectrum_N_ge_3
-- name    : CptpJordanHealingGoldilocksMlsi.thm08_anisotropic_dissipator_spectrum_N_ge_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:57:19.937502+00:00
-- url     : https://prove2.me/theorems/4b37ac8b-8eff-5140-97df-f8c3fa8ca782
-- title:
--   Thm08 anisotropic dissipator spectrum N ge 3: Theorem 8: Genuine Anisotropy of the Healed Dissipator in N >= 3:
-- statement:
--   Theorem 8: Genuine Anisotropy of the Healed Dissipator in N >= 3:
--       for pure downward healing (gd=1, gu=0, wd=1/2, wp=1/2), the three dissipator rates
--       (4*lam = -4, -(N+2), -2*(N+1)) are pairwise strictly distinct for every N >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm08_anisotropic_dissipator_spectrum_N_ge_3` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L122-L127

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm08_anisotropic_dissipator_spectrum_N_ge_3 (N : Int) (hN : N ≥ 3) :
    -2 * (N + 1) < -(N + 2) ∧ -(N + 2) < -4 := by sorry
