-- Prove2me | Theorems.hex_b6.hex_b9.Thm_BBDisclosure_Total_existU_devB
-- name    : BBDisclosure.Total.existU_devB
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:14.943432+00:00
-- url     : https://prove2.me/theorems/b6b9066b-7e8c-5bf9-8622-6fbf1e12d3f1
-- title:
--   No profitable first-period deviation for firm B under uniform disclosure
-- statement:
--   Let $0<c<5/36$ and let $p^*$ be the symmetric equilibrium price of (9),
--   $$p^*=\\tfrac23\\big(2-c+\\tfrac{c}{\\sqrt{1+27c}}\\big).$$
--   Fix a first-period share $x\in(0,1)$, a second-period equilibrium $e$ at $x$, and a second-period equilibrium $e'$ at $\tfrac12$. Let $\Psi(x)=\mathrm{LHS}_6(e,0,x)-\mathrm{RHS}_6(e,0,x)$. If A charges $p^*$, then B's first-period price that makes $x$ the marginal consumer is $p_{b1}=p^*-\Psi(x)$. If this price is nonnegative, then
--   $$\big(p^*-\Psi(x)\big)(1-x)+\mathbb E[\pi_{b2}](x,e)\;\le\;\tfrac12\,p^*+\mathbb E[\pi_{b2}]\big(\tfrac12,e'\big).$$
--
--   This is the mirror image of firm A's no-deviation bound. It is the global no-deviation condition for firm B behind (9).
--
--   **Formalization Note.** $\mathbb E[\pi_{b2}]$ is `exAnteB_U`.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §3 (pp. 8515–8517), equations (1), (6), (8), (9); the global-deviation checks behind (9) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existU_devB (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (e e' : BBDisclosure.Stage2.ProfileU) (he : BBDisclosure.Stage2.IsStage2EqU c x e)
    (he' : BBDisclosure.Stage2.IsStage2EqU c (1 / 2) e')
    (hp : 0 ≤ 2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) - (lhs6 e 0 x - rhs6 e 0 x)) :
    (2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) - (lhs6 e 0 x - rhs6 e 0 x)) * (1 - x)
        + BBDisclosure.Stage2.exAnteB_U c x e ≤
      2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) * (1 - 1 / 2)
        + BBDisclosure.Stage2.exAnteB_U c (1 / 2) e' := by sorry

end BBDisclosure.Total
