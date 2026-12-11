-- Prove2me | Theorems.hex_97.hex_e8.Thm_BesselRatioRiccatiV3_riccati_derivative_and_turan_deficit_positivity
-- name    : BesselRatioRiccatiV3.riccati_derivative_and_turan_deficit_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:29:05.364029+00:00
-- url     : https://prove2.me/theorems/97e807cc-788a-56a9-869f-ba1c5a0a5842
-- title:
--   Riccati derivative and turan deficit positivity: (4.1) Riccati derivative positivity and Baricz-Segura Turan deficit identity:
-- statement:
--   (4.1) Riccati derivative positivity and Baricz-Segura Turan deficit identity:
--       Given 0 < r < U_nu^{Amos}(x) = x / (nu + 1/2 + s) (s^2 = (nu+1/2)^2 + x^2):
--       (i)  Riccati derivative r'(x) = 1 - ((2*nu + 1)/x)*r - r^2 > 0 strictly;
--       (ii) Exact Turan deficit decomposition:
--            1 - (2*nu/x)*r - r^2 = [1 - ((2*nu + 1)/x)*r - r^2] + r/x > r/x > 0!
--       Cleared over Int with nu = n/q >= 0, x = xN/xD > 0, r = rN/rD > 0,
--       s = sN/(2*q*xD) > 0 with sN^2 = ((2n+q)*xD)^2 + (2*q*xN)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.riccati_derivative_and_turan_deficit_positivity` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L409-L455

theorem BesselRatioRiccatiV3.riccati_derivative_and_turan_deficit_positivity
    (n q xN xD rN rD sN : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hxN : 0 < xN) (hxD : 0 < xD)
    (hrN : 0 < rN) (hrD : 0 < rD) (hsN : 0 < sN)
    (hsq : sN * sN = ((2 * n + q) * xD) * ((2 * n + q) * xD) + (2 * q * xN) * (2 * q * xN))
    (hr_lt : rN * ((2 * n + q) * xD + sN) < (2 * q * xN) * rD) :
    let derivCleared := q * xN * rD * rD - (2 * n + q) * xD * rN * rD - q * xN * rN * rN
    let turanCleared := q * xN * rD * rD - 2 * n * xD * rN * rD - q * xN * rN * rN
    (0 < derivCleared) ∧
    (turanCleared = derivCleared + q * xD * rN * rD) ∧
    (q * xD * rN * rD < turanCleared) := by sorry
