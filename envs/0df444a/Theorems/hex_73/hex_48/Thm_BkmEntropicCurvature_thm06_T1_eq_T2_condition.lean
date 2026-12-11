-- Prove2me | Theorems.hex_73.hex_48.Thm_BkmEntropicCurvature_thm06_T1_eq_T2_condition
-- name    : BkmEntropicCurvature.thm06_T1_eq_T2_condition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:14:41.125598+00:00
-- url     : https://prove2.me/theorems/7348d9be-4a93-5b4e-9a18-9a7f59d90ebb
-- title:
--   Thm06 T1 eq T2 condition: Theorem 6: Exact T1 = T2 condition g2 = g1 <=> gp = (gd + gu)/4 (cleared denominator 4):
-- statement:
--   Theorem 6: Exact T1 = T2 condition g2 = g1 <=> gp = (gd + gu)/4 (cleared denominator 4):
--       (gd + gu)/2 + 2*gp = gd + gu <=> 4*gp = gd + gu.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm06_T1_eq_T2_condition` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L128-L132

theorem BkmEntropicCurvature.thm06_T1_eq_T2_condition (gd gu gp : Int) :
    (2 * (gd + gu) + 8 * gp = 4 * (gd + gu)) ↔ (4 * gp = gd + gu) := by sorry
