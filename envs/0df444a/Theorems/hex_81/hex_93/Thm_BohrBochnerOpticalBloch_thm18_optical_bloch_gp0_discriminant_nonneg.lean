-- Prove2me | Theorems.hex_81.hex_93.Thm_BohrBochnerOpticalBloch_thm18_optical_bloch_gp0_discriminant_nonneg
-- name    : BohrBochnerOpticalBloch.thm18_optical_bloch_gp0_discriminant_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:36:33.030989+00:00
-- url     : https://prove2.me/theorems/81931341-4395-5ff9-9309-b119fbd67616
-- title:
--   Thm18 optical bloch gp0 discriminant nonneg: Theorem 18: Exact discriminant positivity of P1(k) at gp = 0 for all gd, gu > 0, Om:
-- statement:
--   Theorem 18: Exact discriminant positivity of P1(k) at gp = 0 for all gd, gu > 0, Om:
--       Delta(P1) = 16*Om^2*(Om^2*(gd + gu)^2 + 4*gd^3*gu) >= 0 (exact sum of squares!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm18_optical_bloch_gp0_discriminant_nonneg` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L197-L219

theorem BohrBochnerOpticalBloch.thm18_optical_bloch_gp0_discriminant_nonneg (gd gu Om : Int)
    (hgd : 0 < gd) (hgu : 0 < gu) :
    let b := -4 * (gd + gu) * (gd * gu - Om * Om)
    let a := 4 * gd * gu
    let c := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)
    b * b - 4 * a * c = 16 * (Om * Om * Om * Om * (gd + gu) * (gd + gu) +
                              4 * Om * Om * gd * gd * gd * gu) /\
    0 <= b * b - 4 * a * c := by sorry
