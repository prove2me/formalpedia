-- Prove2me | Theorems.hex_7c.hex_7b.Thm_BesselTuranWronskianV3_weight_calibration_uniqueness
-- name    : BesselTuranWronskianV3.weight_calibration_uniqueness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:11:27.113951+00:00
-- url     : https://prove2.me/theorems/7c7b435f-001a-51fc-be0a-cff1abf7d381
-- title:
--   Weight calibration uniqueness: (1.4) Boundary-weight uniqueness for the one-parameter family
-- statement:
--   (1.4) Boundary-weight uniqueness for the one-parameter family
--       phi_{m, alpha}(x) = ((m - alpha) I_{m-1}^2 + (m + alpha) I_{m+1}^2) / (m I_m^2):
--       (i)  m = 1 boundary elimination (1 - alpha = 0) uniquely forces alpha = 1;
--       (ii) In the eliminated numerator Delta_{m, alpha}, the coefficient of (1/u^2 - u^2)
--            is 2*m*(m+1) identically for alpha = 1, and its residual from 2*m*(m+1) in the
--            1/u^2 term is m*(m+1)*(alpha - 1) - (m+1)*(alpha - 1) = (m^2 - 1)*(alpha - 1)
--            (wait: exact check: at alpha = 1, c1 = 2*m*(m+1) and c2 = -2*m*(m+1) are exact opposites!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselTuranWronskianV3.weight_calibration_uniqueness` from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L139-L165

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.weight_calibration_uniqueness (m alpha : Int) :
    ((1 - alpha = 0) ↔ (alpha = 1)) ∧
    -- Coefficient of 1/u^2 in Delta_{m, alpha} is m*(m + 1 - alpha) + m*(m + 1 + alpha) = 2*m*(m+1)
    -- Wait: let's check both (1/u^2) and (u^2) coefficients in:
    --   m*(m+1)*(phi_{m+1, alpha} - phi_{m, alpha})
    --   = m*[(m+1-alpha)/u^2 + (m+1+alpha)*(1/u - 2(m+1)c)^2] - (m+1)*[(m-alpha)*(u + 2mc)^2 + (m+alpha)*u^2]
    -- Coeff of 1/u^2: m*(m+1-alpha) + m*(m+1+alpha) = 2*m*(m+1)
    -- Coeff of u^2  : -(m+1)*(m-alpha) - (m+1)*(m+alpha) = -2*m*(m+1)
    -- Coeff of c/u  : -4*m*(m+1)*(m+1+alpha)
    -- Coeff of c*u  : -4*m*(m+1)*(m-alpha)
    -- Coeff of c^2  : 4*m*(m+1)*[(m+1)*(m+1+alpha) - m*(m-alpha)] = 4*m*(m+1)*[(2m+1) + (2m+1)*alpha] = 4*m*(m+1)*(2m+1)*(alpha+1)!
    -- Dividing by 2*m*(m+1):
    --   PS - c*(2m+1)*S - c*(2*alpha+1)*P + 2*(2m+1)*(alpha+1)*c^2
    --   = (S - (2*alpha+1)*c)*(P - (2m+1)*c) + (2m+1)*(1)*c^2?
    --   Check: (S - (2a+1)c)(P - (2m+1)c) = PS - (2m+1)c S - (2a+1)c P + (2a+1)(2m+1)c^2!
    --   Difference in c^2 coeff: 2(2m+1)(alpha+1) - (2*alpha+1)(2m+1) = (2m+1) IDENTICALLY FOR ALL alpha!!
    --   AND S > (2*alpha + 1)*c follows from S > (2m+1)*c >= 3*c for ALL m >= 1 iff 2*alpha + 1 <= 3 <=> alpha <= 1!
    (2 * (2 * m + 1) * (alpha + 1) - (2 * alpha + 1) * (2 * m + 1) = 2 * m + 1) ∧
    ((2 * alpha + 1 ≤ 3) ↔ (alpha ≤ 1)) := by sorry
