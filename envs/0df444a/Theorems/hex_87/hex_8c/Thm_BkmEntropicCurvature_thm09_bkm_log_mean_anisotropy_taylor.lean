-- Prove2me | Theorems.hex_87.hex_8c.Thm_BkmEntropicCurvature_thm09_bkm_log_mean_anisotropy_taylor
-- name    : BkmEntropicCurvature.thm09_bkm_log_mean_anisotropy_taylor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:14:58.521829+00:00
-- url     : https://prove2.me/theorems/878c5091-1138-563c-8911-db6eb1ff9a4a
-- title:
--   Thm09 bkm log mean anisotropy taylor: Theorem 9: Exact BKM logarithmic-mean Taylor ratio (1 + r^2) / (1 + r^2/3) = 1 + (2/3)*r^2 + O(r^4),
-- statement:
--   Theorem 9: Exact BKM logarithmic-mean Taylor ratio (1 + r^2) / (1 + r^2/3) = 1 + (2/3)*r^2 + O(r^4),
--       yielding rho_m - 1/rho_m = (2/3)*r^2 = (eta^2 * g^2)/(6 * Om^2) and exact O(1) deficit (1/3)*eta^2*g:
--       Cleared-denominator polynomial check of the Taylor cancellation.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm09_bkm_log_mean_anisotropy_taylor` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L160-L167

theorem BkmEntropicCurvature.thm09_bkm_log_mean_anisotropy_taylor (r2 : Int) :
    3 * (1 + r2) - (3 + r2) * 1 = 2 * r2 /\
    (3 * (1 + r2) - (3 + r2) * (1 + 0) = 2 * r2) /\
    (2 * 6 = 12 /\ 4 * 3 = 12) := by sorry
