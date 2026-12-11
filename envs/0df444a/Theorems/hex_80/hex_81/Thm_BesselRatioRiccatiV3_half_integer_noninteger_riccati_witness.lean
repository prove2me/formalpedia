-- Prove2me | Theorems.hex_80.hex_81.Thm_BesselRatioRiccatiV3_half_integer_noninteger_riccati_witness
-- name    : BesselRatioRiccatiV3.half_integer_noninteger_riccati_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:29:17.274795+00:00
-- url     : https://prove2.me/theorems/80817e1d-7a28-5ec3-a402-fdec9572c80e
-- title:
--   Half integer noninteger riccati witness: (4.3) Exact non-integer half-order Riccati witnesses (nu = -1/2 and nu = +1/2):
-- statement:
--   (4.3) Exact non-integer half-order Riccati witnesses (nu = -1/2 and nu = +1/2):
--       For S = sinh(x), C = cosh(x) satisfying C^2 - S^2 = 1:
--         (i)  At nu = -1/2: r(x) = S/C = tanh(x) satisfies r' = 1/C^2 = 1 - (S/C)^2 (cleared: 1 = C^2 - S^2);
--         (ii) At nu = +1/2: r(x) = C/S - 1/x = coth(x) - 1/x satisfies
--              r' = -1/S^2 + 1/x^2 = 1 - (2/x)*r - r^2
--              (cleared by S^2*x^2: S^2 - x^2 = S^2*x^2 - 2*S*(C*x - S) - (C*x - S)^2)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.half_integer_noninteger_riccati_witness` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L481-L492

theorem BesselRatioRiccatiV3.half_integer_noninteger_riccati_witness
    (S C x : Int) (hpyth : C * C - S * S = 1) :
    (1 = C * C - S * S) ∧
    (S * S - x * x =
      S * S * x * x - 2 * S * (C * x - S) - (C * x - S) * (C * x - S)) := by sorry
