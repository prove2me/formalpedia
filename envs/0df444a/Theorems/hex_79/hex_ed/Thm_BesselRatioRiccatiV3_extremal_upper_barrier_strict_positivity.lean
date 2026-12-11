-- Prove2me | Theorems.hex_79.hex_ed.Thm_BesselRatioRiccatiV3_extremal_upper_barrier_strict_positivity
-- name    : BesselRatioRiccatiV3.extremal_upper_barrier_strict_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:28:41.150672+00:00
-- url     : https://prove2.me/theorems/79edaf18-d4c7-5f9b-9b1a-b1365ae9f944
-- title:
--   Extremal upper barrier strict positivity: (1.2) Extremal Segura-type Upper Barrier (alpha = nu + 1/2, beta^2 = (nu+1/2)*(nu+3/2)):
-- statement:
--   (1.2) Extremal Segura-type Upper Barrier (alpha = nu + 1/2, beta^2 = (nu+1/2)*(nu+3/2)):
--       Clearing with common denominator d = 2*q > 0 (where nu = n/q >= 0):
--       BOTH leading coefficients vanish identically and the cleared Riccati residual
--       equals strictly positive 2*q*(2n+q)*(2n+3q) > 0 for ALL nu >= 0 and x > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.extremal_upper_barrier_strict_positivity` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L38-L72

theorem BesselRatioRiccatiV3.extremal_upper_barrier_strict_positivity
    (n q xN sN : Int) (hn : 0 ≤ n) (hq : 0 < q) :
    let d := 2 * q
    let nuN := 2 * n
    let aN := 2 * n + q
    let b2N := (2 * n + q) * (2 * n + 3 * q)
    let rhsCleared :=
      (2 * nuN + d - 2 * aN) * xN * xN +
      ((2 * nuN + 2 * d) * aN - aN * aN - b2N) * sN +
      2 * b2N * (nuN + d - aN)
    (2 * nuN + d - 2 * aN = 0) ∧
    ((2 * nuN + 2 * d) * aN - aN * aN - b2N = 0) ∧
    (rhsCleared = 2 * q * (2 * n + q) * (2 * n + 3 * q)) ∧
    (0 < rhsCleared) := by sorry
