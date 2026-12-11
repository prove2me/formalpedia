-- Prove2me | Theorems.hex_75.hex_d9.Thm_BesselRatioRiccatiV3_riccati_two_param_residual_identity
-- name    : BesselRatioRiccatiV3.riccati_two_param_residual_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:28:34.665201+00:00
-- url     : https://prove2.me/theorems/75d9eac5-dfde-5b30-96e9-3f7c314a1359
-- title:
--   Riccati two param residual identity: (1.1) Exact two-parameter Riccati residual identity (over Int, valid over R
-- statement:
--   (1.1) Exact two-parameter Riccati residual identity (over Int, valid over R
--       for any real order nu = nuN/d, barrier parameters alpha = aN/d, beta^2 = b2N/d^2,
--       argument x = xN/d > 0, and radical s = sN/d > 0 with s^2 = beta^2 + x^2):
--       For B_{alpha, beta}(x) = x / (alpha + s),
--         s * (alpha + s)^2 * [ B'(x) - (1 - ((2*nu + 1)/x)*B(x) - B(x)^2) ]
--           = (2*nu + 1 - 2*alpha) * x^2
--             + ((2*nu + 2)*alpha - alpha^2 - beta^2) * s
--             + 2 * beta^2 * (nu + 1 - alpha).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.riccati_two_param_residual_identity` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L18-L36

theorem BesselRatioRiccatiV3.riccati_two_param_residual_identity
    (nuN d aN b2N xN sN : Int) (hsq : sN * sN = b2N + xN * xN) :
    let lhsCleared :=
      (aN * sN + b2N) * d -
      sN * ((aN + sN) * (aN + sN) - (2 * nuN + d) * (aN + sN) - xN * xN)
    let rhsCleared :=
      (2 * nuN + d - 2 * aN) * xN * xN +
      ((2 * nuN + 2 * d) * aN - aN * aN - b2N) * sN +
      2 * b2N * (nuN + d - aN)
    lhsCleared = rhsCleared := by sorry
