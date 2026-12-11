-- Prove2me | Theorems.hex_a5.hex_5b.Thm_BkmEntropicCurvature_thm29_tau1_qutrit_rational_denominators
-- name    : BkmEntropicCurvature.thm29_tau1_qutrit_rational_denominators
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:16:51.826708+00:00
-- url     : https://prove2.me/theorems/a55baa3f-d77e-5621-8cd4-f775149af5ec
-- title:
--   Thm29 tau1 qutrit rational denominators: Theorem 29: Exact tau = 1 qutrit (N = 3) anharmonic Bohr frequencies {0, +-1, +-4, +-5}
-- statement:
--   Theorem 29: Exact tau = 1 qutrit (N = 3) anharmonic Bohr frequencies {0, +-1, +-4, +-5}
--       and rational Cauchy-Bochner denominator check: for tau = 1, w in {1, 4, 5},
--       1 + w^2 in {2, 17, 26}, all strictly positive integers yielding 100% rational Q(i) witness!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm29_tau1_qutrit_rational_denominators` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L423-L429

theorem BkmEntropicCurvature.thm29_tau1_qutrit_rational_denominators :
    (1 + 1 * 1 = (2 : Int)) /\ (1 + 4 * 4 = (17 : Int)) /\ (1 + 5 * 5 = (26 : Int)) /\
    (3 * (3 - 1) = (6 : Int)) := by sorry
