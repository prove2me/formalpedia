-- Prove2me | Theorems.hex_53.hex_4c.Thm_BohrBochnerOpticalBloch_thm21_optical_bloch_T0_undriven_discontinuity
-- name    : BohrBochnerOpticalBloch.thm21_optical_bloch_T0_undriven_discontinuity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:35:21.854246+00:00
-- url     : https://prove2.me/theorems/534c598b-23b8-5610-8a5b-a055c4161381
-- title:
--   Thm21 optical bloch T0 undriven discontinuity: Theorem 21: Exact T = 0, Om = 0 Optical Bloch block-{0,5} eigenvalue identity and
-- statement:
--   Theorem 21: Exact T = 0, Om = 0 Optical Bloch block-{0,5} eigenvalue identity and
--       discontinuity at gp -> 0+:
--       On {0, 5} at gu = 0, G2 - (gd/2)*G1 = diag(gd*gp + 4*gp^2, 0) >= 0, while on index 3,
--       (G2)_{3,3} = 4*gp^2 = (2*gp) * (2*gp) = (2*gp)*(G1)_{3,3}, giving eigenvalue 2*gp < gd/2
--       whenever 0 < 4*gp < gd!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm21_optical_bloch_T0_undriven_discontinuity` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L273-L286

theorem BohrBochnerOpticalBloch.thm21_optical_bloch_T0_undriven_discontinuity (gd gp : Int)
    (hgd : 0 < gd) (hgp : 0 < gp) :
    (((gd + 4 * gp) * (gd + 4 * gp) - gd * (gd + 4 * gp)) = 4 * (gd * gp) + 16 * (gp * gp)) /\
    (0 < 4 * (gd * gp) + 16 * (gp * gp)) /\
    (4 * gp < gd -> 2 * (2 * gp) < gd) := by sorry
