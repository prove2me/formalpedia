-- Prove2me | Theorems.hex_cc.hex_21.Thm_BohrBochnerOpticalBloch_thm16_optical_bloch_rabi_threshold_dominance
-- name    : BohrBochnerOpticalBloch.thm16_optical_bloch_rabi_threshold_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:36:27.447808+00:00
-- url     : https://prove2.me/theorems/cc2104b0-d9e9-53ea-8748-1cca991689bb
-- title:
--   Thm16 optical bloch rabi threshold dominance: Theorem 16: Exact Rabi positivity threshold dominance at gp = 0 for gd >= gu > 0:
-- statement:
--   Theorem 16: Exact Rabi positivity threshold dominance at gp = 0 for gd >= gu > 0:
--       P2(0) - P1(0) = 4*Om^2*(gd - gu)*(gd + gu) >= 0, so P1(0) > 0 is the exact threshold.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm16_optical_bloch_rabi_threshold_dominance` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L167-L186

theorem BohrBochnerOpticalBloch.thm16_optical_bloch_rabi_threshold_dominance (gd gu Om : Int)
    (hgd : 0 < gd) (hgu : 0 < gu) (hle : gu <= gd) :
    let c1 := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (3 * gd * gd + 2 * gd * gu + gu * gu)
    let c2 := gd * gu * (gd + gu) * (gd + gu) - 2 * Om * Om * (gd * gd + 2 * gd * gu + 3 * gu * gu)
    c2 - c1 = 4 * Om * Om * (gd - gu) * (gd + gu) /\ 0 <= c2 - c1 := by sorry
