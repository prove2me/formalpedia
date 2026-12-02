-- Prove2me | Theorems.hex_5d.hex_5d.Thm_BBDisclosure_Total_existB_selection
-- name    : BBDisclosure.Total.existB_selection
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:20:17.116915+00:00
-- url     : https://prove2.me/theorems/5d5d9d0d-f067-593f-9d51-38c389549e5b
-- title:
--   Continuous selection of second-period equilibria under BBD
-- statement:
--   Let $0<c<5/36$ be the unit disclosure cost. Under **behavior-based disclosure** (BBD) there is a selection $x\mapsto e(x)$ of second-period equilibria such that:
--
--   1. $e(x)$ is a second-period BBD equilibrium at first-period share $x$ for every $x\in[0,1]$: the four disclosure thresholds $\hat q_{ao},\hat q_{an},\hat q_{bo},\hat q_{bn}$ and the turf prices are mutual best responses;
--   2. the marginal consumer's net preference in (15) at zero first-period prices,
--   $$\Psi(x)=\mathrm{LHS}_{15}\big(e(x),0,x\big)-\mathrm{RHS}_{15}\big(e(x),0,x\big),$$
--   is continuous on $(0,1)$.
--
--   At first-period prices $(p_{a1},p_{b1})$ the difference of the two sides of (15) is $\Psi(x)-p_{a1}+p_{b1}$, so continuity of $\Psi$ makes the share equation (15) solvable by the intermediate value theorem. This is the first ingredient of the existence half of (17).
--
--   **Formalization Note.** The statement uses `IsStage2EqBBD`, `lhs15` and `rhs15` from the platform definitions `Def_BBDisclosure_Stage2_Model` and `Def_BBDisclosure_Total_Game`.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §4 (pp. 8517–8519), equations (10), (15), (8), (17); the global-deviation checks behind (17) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existB_selection (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) :
    ∃ e : ℝ → BBDisclosure.Stage2.ProfileBBD,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsStage2EqBBD c x (e x)) ∧
      ContinuousOn (fun x => lhs15 (e x) 0 x - rhs15 (e x) 0 x) (Set.Ioo 0 1) := by sorry

end BBDisclosure.Total
