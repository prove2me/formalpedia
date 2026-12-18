-- Prove2me | Theorems.hex_c4.hex_6e.Thm_BudgetWelfare_theorem_3_welfare_dominance
-- name    : BudgetWelfare.theorem_3_welfare_dominance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:12.602494+00:00
-- url     : https://prove2.me/theorems/c46ee818-74a5-51a2-83d6-09b34cc998d4
-- title:
--   Theorem 3 — welfare dominance among moving-phantom mechanisms (all eight relations)
-- statement:
--   **Theorem 3.** The following relations hold:
--   (i) Util is welfare-maximizing and Constant is welfare-minimizing among moving-phantom mechanisms;
--   (ii) UtilProp is welfare-maximizing and Fan is welfare-minimizing among single-minded proportional moving-phantom mechanisms;
--   (iii) PiecewiseUniform $\trianglerighteq$ IndependentMarkets and Ladder $\trianglerighteq$ IndependentMarkets, but PiecewiseUniform and Ladder are incomparable according to $\trianglerighteq$ (neither dominates the other);
--   (iv) Fan $\trianglerighteq$ GreedyMax.
--
--   Here $A \trianglerighteq B$ means $w(A(P)) \ge w(B(P))$ for every profile, and "welfare-maximizing (minimizing) within a class" means dominating (being dominated by) every mechanism of the class.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
--   - encoding: "moving-phantom mechanism" → IsMovingPhantomMech B: for some phantom family F, B(P) is a normalization-time output of F_n on every profile; reason: same class, by the uniqueness of the normalization-time output cited from Freeman et al.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Theorem 3, p. 17 (PDF p. 18); proof §4 and Appendix A.3, pp. 19, 29–31 (PDF pp. 20, 30–32)

import Mathlib
import Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
import Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional
import Definitions.hex_c6.hex_6f.Def_BudgetWelfare_Dominance

namespace BudgetWelfare

/-- **Theorem 3** (arXiv:2602.23027v2, p. 17, PDF p. 18; proof Appendix A.3, pp. 29–31):
(i) Util is welfare-maximizing and Constant is welfare-minimizing among moving-phantom mechanisms;
(ii) UtilProp is welfare-maximizing and Fan is welfare-minimizing among single-minded proportional
moving-phantom mechanisms;
(iii) PiecewiseUniform ⊵ IndependentMarkets and Ladder ⊵ IndependentMarkets, but PiecewiseUniform
and Ladder are incomparable according to ⊵;
(iv) Fan ⊵ GreedyMax. -/
theorem theorem_3_welfare_dominance :
    -- (i)
    (∀ B : Mechanism, IsMovingPhantomMech B → WelfareDominates util B) ∧
    (∀ B : Mechanism, IsMovingPhantomMech B → WelfareDominates B constantMech) ∧
    -- (ii)
    (∀ B : Mechanism, IsMovingPhantomMech B → SMProportional B →
      WelfareDominates utilProp B) ∧
    (∀ B : Mechanism, IsMovingPhantomMech B → SMProportional B → WelfareDominates B fan) ∧
    -- (iii)
    WelfareDominates piecewiseUniform independentMarkets ∧
    WelfareDominates ladder independentMarkets ∧
    ¬ WelfareDominates piecewiseUniform ladder ∧ ¬ WelfareDominates ladder piecewiseUniform ∧
    -- (iv)
    WelfareDominates fan greedyMax := by sorry

end BudgetWelfare
