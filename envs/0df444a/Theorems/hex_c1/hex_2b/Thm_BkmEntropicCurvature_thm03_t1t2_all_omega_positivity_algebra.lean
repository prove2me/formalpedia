-- Prove2me | Theorems.hex_c1.hex_2b.Thm_BkmEntropicCurvature_thm03_t1t2_all_omega_positivity_algebra
-- name    : BkmEntropicCurvature.thm03_t1t2_all_omega_positivity_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:14:23.451032+00:00
-- url     : https://prove2.me/theorems/c12b7d43-65a5-58fd-a067-ffa3111c5274
-- title:
--   Thm03 t1t2 all omega positivity algebra: Theorem 3: Exact algebraic core of Theorem 3.1(iii)(b) all-Omega positivity at T1 = T2:
-- statement:
--   Theorem 3: Exact algebraic core of Theorem 3.1(iii)(b) all-Omega positivity at T1 = T2:
--       For any g > 0, d > 0, w > 0 with 2 * d * (d + w) < g^2, we have strictly
--       g^2 - d^2 > d * w > 0 AND 2 * (d^2 * (g^2 - d^2) + d^2 * w^2) < g^2 * (g^2 - d^2),
--       proving lambda_-(Curv_yz) = g - sqrt(d^2 + d^2*w^2/(g^2-d^2)) > (1 - 1/sqrt(2))*g > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm03_t1t2_all_omega_positivity_algebra` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L64-L92

theorem BkmEntropicCurvature.thm03_t1t2_all_omega_positivity_algebra (g d w : Int)
    (hd : d > 0) (hw : w > 0) (hbound : 2 * (d * (d + w)) < g * g) :
    (g * g - d * d > d * w) /\
    (2 * (d * d * (g * g - d * d) + d * d * w * w) < g * g * (g * g - d * d)) := by sorry
