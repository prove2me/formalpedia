-- Prove2me | Theorems.hex_b0.hex_d4.Thm_BBDisclosure_Total_existB_corners
-- name    : BBDisclosure.Total.existB_corners
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:20:17.324243+00:00
-- url     : https://prove2.me/theorems/b0d483b4-5876-5ef5-8983-cf7e750012fc
-- title:
--   Corner deviations under behavior-based disclosure
-- statement:
--   Let $0<c<5/36$, let $p^*_B=\tfrac43-\frac{c(5+54c)}{3\sqrt{1+12c}}+\frac{c(5+162c)}{3\sqrt{1+108c}}$ be the BBD equilibrium price of (17), and let $e_0,e_1,e'$ be second-period BBD equilibria at shares $0$, $1$ and $\tfrac12$. Write $\Psi_e(y)=\mathrm{LHS}_{15}(e,0,y)-\mathrm{RHS}_{15}(e,0,y)$. Then:
--
--   1. for $y\in[\tfrac34,1)$ and every second-period BBD equilibrium $e$ at $y$, $\Psi_e(y)\le 3-4y$;
--   2. for $y\in(0,\tfrac14]$ and every second-period BBD equilibrium $e$ at $y$, $\Psi_e(y)\ge 1-4y$;
--   3. $\mathbb E[\pi_{a2}](0,e_0)\le \tfrac12p^*_B+\mathbb E[\pi_{a2}](\tfrac12,e')$;
--   4. for every $0\le p_{a1}\le p^*_B-1$: $p_{a1}+\mathbb E[\pi_{a2}](1,e_1)\le \tfrac12p^*_B+\mathbb E[\pi_{a2}](\tfrac12,e')$;
--   5. $\mathbb E[\pi_{b2}](1,e_1)\le \tfrac12p^*_B+\mathbb E[\pi_{b2}](\tfrac12,e')$;
--   6. for every $0\le p_{b1}\le p^*_B-1$: $p_{b1}+\mathbb E[\pi_{b2}](0,e_0)\le \tfrac12p^*_B+\mathbb E[\pi_{b2}](\tfrac12,e')$.
--
--   These are the corner cases of the global no-deviation conditions behind (17): a first-period deviation that hands the whole market to one firm is never profitable. Items 1 and 2 bound how low a price can be while still giving the deviator the whole market.
--
--   **Formalization Note.** $\mathbb E[\pi_{a2}]$ and $\mathbb E[\pi_{b2}]$ are `exAnteA_BBD` and `exAnteB_BBD` (second-period profits net of disclosure costs, (10)).
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §4 (pp. 8517–8519), equations (10), (15), (8), (17); the global-deviation checks behind (17) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existB_corners (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36)
    (e0 e1 e' : BBDisclosure.Stage2.ProfileBBD) (he0 : BBDisclosure.Stage2.IsStage2EqBBD c 0 e0)
    (he1 : BBDisclosure.Stage2.IsStage2EqBBD c 1 e1)
    (he' : BBDisclosure.Stage2.IsStage2EqBBD c (1 / 2) e') :
    (∀ y ∈ Set.Ico (3 / 4 : ℝ) 1, ∀ e : BBDisclosure.Stage2.ProfileBBD,
        BBDisclosure.Stage2.IsStage2EqBBD c y e → lhs15 e 0 y - rhs15 e 0 y ≤ 3 - 4 * y) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ e : BBDisclosure.Stage2.ProfileBBD,
        BBDisclosure.Stage2.IsStage2EqBBD c y e → 1 - 4 * y ≤ lhs15 e 0 y - rhs15 e 0 y) ∧
    BBDisclosure.Stage2.exAnteA_BBD c 0 e0 ≤
      (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) * (1 / 2)
        + BBDisclosure.Stage2.exAnteA_BBD c (1 / 2) e' ∧
    (∀ pa1 : ℝ, 0 ≤ pa1 → pa1 ≤ (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) - 1 →
      pa1 * 1 + BBDisclosure.Stage2.exAnteA_BBD c 1 e1 ≤
        (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) * (1 / 2)
          + BBDisclosure.Stage2.exAnteA_BBD c (1 / 2) e') ∧
    BBDisclosure.Stage2.exAnteB_BBD c 1 e1 ≤
      (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) * (1 - 1 / 2)
        + BBDisclosure.Stage2.exAnteB_BBD c (1 / 2) e' ∧
    (∀ pb1 : ℝ, 0 ≤ pb1 → pb1 ≤ (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) - 1 →
      pb1 * (1 - 0) + BBDisclosure.Stage2.exAnteB_BBD c 0 e0 ≤
        (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) * (1 - 1 / 2)
          + BBDisclosure.Stage2.exAnteB_BBD c (1 / 2) e') := by sorry

end BBDisclosure.Total
