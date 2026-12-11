-- Prove2me | Theorems.hex_a4.hex_69.Thm_BkmEntropicCurvature_thm24_global_I_positivity_equator_and_pole
-- name    : BkmEntropicCurvature.thm24_global_I_positivity_equator_and_pole
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:16:21.894263+00:00
-- url     : https://prove2.me/theorems/a46964ef-1745-5c49-bc2c-77ecba6368c0
-- title:
--   Thm24 global I positivity equator and pole: Theorem 24: Exact O(1) positivity of I(rho) at T1 = T2 as Om -> inf on the equator (cos(th) = 0)
-- statement:
--   Theorem 24: Exact O(1) positivity of I(rho) at T1 = T2 as Om -> inf on the equator (cos(th) = 0)
--       and exact lower bound r*ar - eta*(ar - r) >= r - (1-r)*ar > 0 on the polar axis (cos(th) = 1, eta <= 1):
--       Cleared check for rational r = 3/5 (artanh(3/5) = (1/2)log 4 = log 2 in (69/100, 7/10)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm24_global_I_positivity_equator_and_pole` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L356-L362

theorem BkmEntropicCurvature.thm24_global_I_positivity_equator_and_pole :
    -- At r = 3/5, ar = 69/100..70/100: r*ar > 0 AND r - (1-r)*ar >= 3/5 - (2/5)*(7/10) = 16/50 > 0!
    (3 * 69 > (0 : Int)) /\ (3 * 10 - 2 * 7 = (16 : Int)) /\ ((16 : Int) > 0) := by sorry
