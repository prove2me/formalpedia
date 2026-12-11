-- Prove2me | Theorems.hex_b6.hex_aa.Thm_BkmEntropicCurvature_thm17_gp0_ness_purity_bound
-- name    : BkmEntropicCurvature.thm17_gp0_ness_purity_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:15:46.140171+00:00
-- url     : https://prove2.me/theorems/b6aac4bd-8a26-5b21-a783-b5a021fc3523
-- title:
--   Thm17 gp0 ness purity bound: Theorem 17: Exact purity identity 1 - r_max^2 = x^2 / (1 + x)^2 at gp = 0 (x = 2*Om^2/h^2):
-- statement:
--   Theorem 17: Exact purity identity 1 - r_max^2 = x^2 / (1 + x)^2 at gp = 0 (x = 2*Om^2/h^2):
--       With r_max^2 = (h^2 * (h^2 + 4*Om^2)) / (h^2 + 2*Om^2)^2 (the T=0 upper bound on r^2),
--       1 - r_max^2 = (2*Om^2)^2 / (h^2 + 2*Om^2)^2 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm17_gp0_ness_purity_bound` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L261-L267

theorem BkmEntropicCurvature.thm17_gp0_ness_purity_bound (h Om : Int) :
    (h * h + 2 * Om * Om) * (h * h + 2 * Om * Om) - h * h * (h * h + 4 * Om * Om)
    = (2 * Om * Om) * (2 * Om * Om) := by sorry
