-- Prove2me | Theorems.hex_63.hex_11.Thm_BohrBochnerOpticalBloch_thm19_zero_temp_rabi_catastrophe
-- name    : BohrBochnerOpticalBloch.thm19_zero_temp_rabi_catastrophe
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:36:39.233414+00:00
-- url     : https://prove2.me/theorems/63113861-87fe-5d3d-914b-a004b514699f
-- title:
--   Thm19 zero temp rabi catastrophe: Theorem 19: Zero-Temperature (gu = 0) Rabi Curvature Catastrophe algebraic witness:
-- statement:
--   Theorem 19: Zero-Temperature (gu = 0) Rabi Curvature Catastrophe algebraic witness:
--       For gp > 0 and Om != 0, det([[0, i*Om*gp], [-i*Om*gp, 4*gp^2 - 2*k*gp]]) = -Om^2*gp^2 < 0
--       for every k; for gp = 0 and Om != 0, the {3, 0} minor is -(Om*gd)^2/4 < 0 for every k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm19_zero_temp_rabi_catastrophe` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L221-L258

theorem BohrBochnerOpticalBloch.thm19_zero_temp_rabi_catastrophe (gd gp Om k : Int)
    (hgd : 0 < gd) (hOm : Om ≠ 0) :
    (0 < gp -> 0 * (4 * gp * gp - 2 * k * gp) - (Om * gp) * (Om * gp) < 0) /\
    (gp = 0 -> 0 * (gd * gd - 2 * k * gd) - (Om * gd) * (Om * gd) < 0) := by sorry
