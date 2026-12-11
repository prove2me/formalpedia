-- Prove2me | Theorems.hex_d9.hex_8f.Thm_CptpJordanHealingGoldilocksMlsi_thm19_n3_symmetric_ray_strict_convexity
-- name    : CptpJordanHealingGoldilocksMlsi.thm19_n3_symmetric_ray_strict_convexity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:58:36.125332+00:00
-- url     : https://prove2.me/theorems/d98f4964-1dc4-55dc-b38b-70242632d568
-- title:
--   Thm19 n3 symmetric ray strict convexity: Theorem 19: Global Strict Convexity on the N=3 Symmetric Ray (x1 = x2 = (3-x0)/2):
-- statement:
--   Theorem 19: Global Strict Convexity on the N=3 Symmetric Ray (x1 = x2 = (3-x0)/2):
--       17 * (17 p^2 - 46 p q + 33 q^2) = (17p - 23q)^2 + 32 q^2 > 0 for all q != 0,
--       proving W_sym''(x0) = 3*(17 x0^2 - 46 x0 + 33)/(x0^2*(3-x0)^2) > 0 everywhere on (0, 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm19_n3_symmetric_ray_strict_convexity` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L237-L243

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm19_n3_symmetric_ray_strict_convexity (p q : Int) :
    17 * (17 * p * p - 46 * p * q + 33 * q * q)
      = (17 * p - 23 * q) * (17 * p - 23 * q) + 32 * q * q := by sorry
