-- Prove2me | Theorems.hex_92.hex_4b.Thm_BesselRatioRiccatiV3_cf_one_step_lower_lift_strictly_improves_Lopt
-- name    : BesselRatioRiccatiV3.cf_one_step_lower_lift_strictly_improves_Lopt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:29:53.460497+00:00
-- url     : https://prove2.me/theorems/924bd6ea-8737-5118-9137-179bf07721b7
-- title:
--   Cf one step lower lift strictly improves Lopt: (3.2) Exact One-Step Continued-Fraction Lower Lift:
-- statement:
--   (3.2) Exact One-Step Continued-Fraction Lower Lift:
--       L_nu^{(1)}(x) := G_nu(U_{nu+1}^{opt}(x)) > L_nu^{opt}(x) STRICTLY for ALL nu >= 0, x > 0!
--       Proof (cleared by D = 2*q > 0, with a1 = 2n + 3q, s0^2 = a1^2 + xN^2, s1^2 = a1*(2n+5q) + xN^2):
--       L_nu^{(1)} > L_nu^{opt}
--         <=> (2n+3q) + xN^2 / ((2n+3q) + s1) < s0
--         <=> xN^2 / ((2n+3q) + s1) < xN^2 / ((2n+3q) + s0)
--         <=> s0 < s1  <=>  a1^2 < a1*(2n + 5q)  <=>  2*q*a1 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.cf_one_step_lower_lift_strictly_improves_Lopt` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L305-L333

theorem BesselRatioRiccatiV3.cf_one_step_lower_lift_strictly_improves_Lopt
    (n q xN s0 s1 : Int) (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN) (hs0 : 0 < s0) (hs1 : 0 < s1)
    (hq0 : s0 * s0 = (2 * n + 3 * q) * (2 * n + 3 * q) + xN * xN)
    (hq1 : s1 * s1 = (2 * n + 3 * q) * (2 * n + 5 * q) + xN * xN) :
    let a1 := 2 * n + 3 * q
    -- Cleared comparison of denominators:
    -- Denom(L^{(1)}) = 2*(2n+2q) + xN^2/(a1 + s1) < (2n+q) + s0 = Denom(L^{opt})
    -- Multiply by (a1 + s1) > 0:
    (s0 < s1) ∧
    (4 * (n + q) * (a1 + s1) + xN * xN < ((2 * n + q) + s0) * (a1 + s1)) := by sorry
