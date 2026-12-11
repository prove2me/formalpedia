-- Prove2me | Theorems.hex_b5.hex_c8.Thm_BkmEntropicCurvature_thm14_gp0_rotated_generator
-- name    : BkmEntropicCurvature.thm14_gp0_rotated_generator
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:15:27.889888+00:00
-- url     : https://prove2.me/theorems/b5c89bf6-397b-5c61-b7ea-bea762a2a330
-- title:
--   Thm14 gp0 rotated generator: Theorem 14: Exact specialization of L_rot at gp = 0 (g1 = 2*g2, writing g2 = h for integer clarity):
-- statement:
--   Theorem 14: Exact specialization of L_rot at gp = 0 (g1 = 2*g2, writing g2 = h for integer clarity):
--       L_nn*(h^2+4*Om^2) = 2*h*(2*Om^2 + h^2), L_tt*(h^2+4*Om^2) = h*(8*Om^2 + h^2),
--       L_nt*(h^2+4*Om^2) = -8*Om^3, L_tn*(h^2+4*Om^2) = 4*Om*(2*Om^2 + h^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm14_gp0_rotated_generator` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L227-L237

theorem BkmEntropicCurvature.thm14_gp0_rotated_generator (h Om : Int) :
    let g1 := 2 * h
    let g2 := h
    (g2 * (4 * Om * Om + g1 * g2) = 2 * h * (2 * Om * Om + h * h)) /\
    (4 * Om * Om * g1 + g2 * g2 * g2 = h * (8 * Om * Om + h * h)) /\
    (2 * Om * (-4 * Om * Om + g1 * g2 - 2 * g2 * g2) = -8 * Om * Om * Om) /\
    (2 * Om * (4 * Om * Om + g1 * g2) = 4 * Om * (2 * Om * Om + h * h)) := by sorry
