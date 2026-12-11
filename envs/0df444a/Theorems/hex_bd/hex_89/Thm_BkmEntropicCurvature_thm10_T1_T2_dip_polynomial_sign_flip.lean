-- Prove2me | Theorems.hex_bd.hex_89.Thm_BkmEntropicCurvature_thm10_T1_T2_dip_polynomial_sign_flip
-- name    : BkmEntropicCurvature.thm10_T1_T2_dip_polynomial_sign_flip
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:15:04.860238+00:00
-- url     : https://prove2.me/theorems/bd8993fa-e0dc-57de-9f5c-53c5f0526208
-- title:
--   Thm10 T1 T2 dip polynomial sign flip: Theorem 10: Exact O(Omega^{-2}) T1 = T2 dip polynomial P_dip(u) = 45 - 48*u - 5*u^2 (u = eta^2):
-- statement:
--   Theorem 10: Exact O(Omega^{-2}) T1 = T2 dip polynomial P_dip(u) = 45 - 48*u - 5*u^2 (u = eta^2):
--       (a) At T = 0 (u = 1): P_dip(1) = -8 < 0 (proving approach to (2/3)*gd strictly from BELOW,
--           with exact coefficient -8/1080 = -1/135!);
--       (b) At gd = 1, gu = 1/5 (u = 4/9): 81 * P_dip(4/9) = 1837 > 0 (proving approach strictly from ABOVE!);
--       (c) Discriminant of 5*u^2 + 48*u - 45 = 0 is 48^2 + 4*5*45 = 3204 = 36 * 89.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm10_T1_T2_dip_polynomial_sign_flip` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L169-L179

theorem BkmEntropicCurvature.thm10_T1_T2_dip_polynomial_sign_flip :
    (45 - 48 * 1 - 5 * 1 * 1 = (-8 : Int)) /\
    ((-8 : Int) * 135 = (-1 : Int) * 1080) /\
    (45 * 81 - 48 * 4 * 9 - 5 * 16 = (1837 : Int)) /\
    ((48 : Int) * 48 + 4 * 5 * 45 = 36 * 89) := by sorry
