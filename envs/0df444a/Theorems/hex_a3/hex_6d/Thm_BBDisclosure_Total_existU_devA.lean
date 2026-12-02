-- Prove2me | Theorems.hex_a3.hex_6d.Thm_BBDisclosure_Total_existU_devA
-- name    : BBDisclosure.Total.existU_devA
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:36.229164+00:00
-- url     : https://prove2.me/theorems/a36d6e0b-7aac-5aeb-9d89-a6bb1dcf73e2
-- title:
--   No profitable first-period deviation for firm A under uniform disclosure
-- statement:
--   Let $0<c<5/36$ and let $p^*$ be the symmetric equilibrium price of (9),
--   $$p^*=\\tfrac23\\big(2-c+\\tfrac{c}{\\sqrt{1+27c}}\\big).$$
--   Fix a first-period share $x\in(0,1)$, a second-period equilibrium $e$ at $x$, and a second-period equilibrium $e'$ at $\tfrac12$. Let $\Psi(x)=\mathrm{LHS}_6(e,0,x)-\mathrm{RHS}_6(e,0,x)$. If B charges $p^*$, then A's first-period price that makes $x$ the marginal consumer is $p_{a1}=p^*+\Psi(x)$. If this price is nonnegative, then
--   $$\big(p^*+\Psi(x)\big)\,x+\mathbb E[\pi_{a2}](x,e)\;\le\;\tfrac12\,p^*+\mathbb E[\pi_{a2}]\big(\tfrac12,e'\big).$$
--
--   So no first-period deviation of firm A that leads to an interior share is profitable. This is the global no-deviation condition for firm A behind (9). The paper checks it numerically in its Online Appendix.
--
--   **Formalization Note.** $\mathbb E[\pi_{a2}]$ is `exAnteA_U`, A's ex ante second-period profit including disclosure costs.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §3 (pp. 8515–8517), equations (1), (6), (8), (9); the global-deviation checks behind (9) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existU_devA (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (e e' : BBDisclosure.Stage2.ProfileU) (he : BBDisclosure.Stage2.IsStage2EqU c x e)
    (he' : BBDisclosure.Stage2.IsStage2EqU c (1 / 2) e')
    (hp : 0 ≤ 2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) + (lhs6 e 0 x - rhs6 e 0 x)) :
    (2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) + (lhs6 e 0 x - rhs6 e 0 x)) * x
        + BBDisclosure.Stage2.exAnteA_U c x e ≤
      2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) * (1 / 2)
        + BBDisclosure.Stage2.exAnteA_U c (1 / 2) e' := by sorry

end BBDisclosure.Total
