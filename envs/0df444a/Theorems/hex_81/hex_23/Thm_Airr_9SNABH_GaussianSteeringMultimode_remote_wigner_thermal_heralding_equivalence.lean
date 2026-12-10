-- Prove2me | Theorems.hex_81.hex_23.Thm_Airr_9SNABH_GaussianSteeringMultimode_remote_wigner_thermal_heralding_equivalence
-- name    : Airr_9SNABH.GaussianSteeringMultimode.remote_wigner_thermal_heralding_equivalence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:15:11.47491+00:00
-- url     : https://prove2.me/theorems/8123b2c1-3172-5807-b749-1ee08f9370b7
-- title:
--   Remote wigner thermal heralding equivalence: Theorem 4.1: Exact joint thermal-heralding remote Wigner-negativity numerator identity
-- statement:
--   Theorem 4.1: Exact joint thermal-heralding remote Wigner-negativity numerator identity.
--       With eta = eN/eD, eps = pN/pD, n_th = tN/tD (all denominators > 0),
--         A = 1 + 2*(1 - eta)*n_th > 0,  pi * W_out(0) = (A - 2*eta*(1 - eps)) / A^2.
--       (i)  At n_th = 0 (tN = 0), W_out(0) < 0 iff 2*eta*(1 - eps) > 1.
--       (ii) At eps = 0 (pN = 0), W_out(0) < 0 iff eta > (1 + 2*n_th)/(2 + 2*n_th) = v/(1+v),
--            IDENTICAL to the non-isotropic Gaussian steering threshold of Theorem 2.1!
--       (iii) At tight-frame saturation eta = k/(2k-1), the exact survival triangle is
--             eps + ((k-1)/k) * n_th < 1/(2k), proved integer-exact below.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SNABH.GaussianSteeringMultimode.remote_wigner_thermal_heralding_equivalence` from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L993-L1028

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.remote_wigner_thermal_heralding_equivalence (k eN eD tN tD pN pD : Int) :
    -- (i) Pure heralding (eps = 0): A - 2*eta < 0  <->  eN * (2*tD + 2*tN) > eD * (tD + 2*tN)
    ((eD * tD + 2 * (eD - eN) * tN - 2 * eN * tD < 0 ↔
      eD * (tD + 2 * tN) < eN * (2 * tD + 2 * tN)) ∧
    -- (ii) Tight-frame saturation eta = k/(2k-1):
    --      (2k-1)*tD*pD + 2*(k-1)*tN*pD - 2*k*tD*(pD - pN) < 0
    --      <-> 2*k*pN*tD + 2*(k-1)*tN*pD < tD*pD
    ((2 * k - 1) * tD * pD + 2 * (k - 1) * tN * pD - 2 * k * tD * (pD - pN) < 0 ↔
      2 * k * pN * tD + 2 * (k - 1) * tN * pD < tD * pD)) := by sorry
