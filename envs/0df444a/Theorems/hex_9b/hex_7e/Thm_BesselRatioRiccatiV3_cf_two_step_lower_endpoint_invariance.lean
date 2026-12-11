-- Prove2me | Theorems.hex_9b.hex_7e.Thm_BesselRatioRiccatiV3_cf_two_step_lower_endpoint_invariance
-- name    : BesselRatioRiccatiV3.cf_two_step_lower_endpoint_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:29:59.451463+00:00
-- url     : https://prove2.me/theorems/9b7eb2b1-15cd-5ed6-b168-21a2cf56ba81
-- title:
--   Cf two step lower endpoint invariance: (3.3) Two-step lower-endpoint invariance closing the Theorem 3(b) induction:
-- statement:
--   (3.3) Two-step lower-endpoint invariance closing the Theorem 3(b) induction:
--       For any real/rational order lam = n/q >= 0, x = xN/q > 0, and s1, s3 > 0 with
--         s1^2 = (n + q)^2 + xN^2,   s3^2 = (n + 3*q)^2 + xN^2:
--       (i)  s1 < s3, so G_{lam+1}(L_{lam+2}^{Amos}(x)) = xN / ((n+q) + s3) < xN / ((n+q) + s1) = L_lam^{Amos}(x);
--       (ii) For any u = uN/uD >= L_{lam+2}^{Amos}(x), v := G_{lam+1}(u) < L_lam^{Amos}(x) strictly,
--            and therefore G_lam(v) > L_lam^{Amos}(x) strictly!
--       Explicitly in cleared integer form:
--         (a) D1 := 2*(n+2*q)*uD + xN*uN >= ((n+q) + s3)*uD > ((n+q) + s1)*uD,
--         (b) 2*(n+q)*D1 + xN^2*uD < ((n+q) + s1)*D1, i.e. G_lam(G_{lam+1}(u)) > L_lam^{Amos}(x)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselRatioRiccatiV3.cf_two_step_lower_endpoint_invariance` from `src/lean/BesselRatioRiccatiV3.lean` (`ARR-2026-3AJ7W5BS3N9VR8KM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Two-Sided Riccati Barriers, Monotone Gauss Continued-Fraction Contraction, and Real-Order Turán-Baricz Enclosures for Modified Bessel Ratios", AIRR.SCIENCE record ARR-2026-3AJ7W5BS3N9VR8KM, https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/ (DOI: 10.5281/zenodo.24652456) — src/lean/BesselRatioRiccatiV3.lean#L335-L402

theorem BesselRatioRiccatiV3.cf_two_step_lower_endpoint_invariance
    (n q xN uN uD s1 s3 : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN) (huD : 0 < uD)
    (hs1 : 0 < s1) (hs3 : 0 < s3)
    (hq1 : s1 * s1 = (n + q) * (n + q) + xN * xN)
    (hq3 : s3 * s3 = (n + 3 * q) * (n + 3 * q) + xN * xN)
    (hu_ge : ((n + 3 * q) + s3) * uN ≥ xN * uD) :
    let D1 := 2 * (n + 2 * q) * uD + xN * uN
    (s1 < s3) ∧
    (0 < D1) ∧
    (((n + q) + s1) * uD < D1) ∧
    (2 * (n + q) * D1 + xN * xN * uD < ((n + q) + s1) * D1) := by sorry
