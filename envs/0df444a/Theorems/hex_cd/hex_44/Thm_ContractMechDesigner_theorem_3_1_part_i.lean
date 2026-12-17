-- Prove2me | Theorems.hex_cd.hex_44.Thm_ContractMechDesigner_theorem_3_1_part_i
-- name    : ContractMechDesigner.theorem_3_1_part_i
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:24:42.613891+00:00
-- url     : https://prove2.me/theorems/cd44926f-f5a6-5cc3-b74a-2b747bc32801
-- title:
--   Theorem 3.1(i): payoff as a sum of winner probabilities
-- statement:
--   This is part (i) of Theorem 3.1 (optimal contract characterization), in the corrected form of the mission goal.
--
--   Let $I$ be an admissible instance with agents $i\in[n]$, outcomes $j\in[m]$ and reward profiles $\gamma_i$, and let $t\in\mathbb R^m_+$ be a contract. Write $F_{t,i}$ for the law of agent $i$'s contracted contribution $w_{t,i}=\langle t,\gamma_i\rangle-c_i$ and $F_t=F_{t,1}\otimes\cdots\otimes F_{t,n}$. Then the principal's equilibrium payoff $U(t)$ (the intermediary answers $t$ with the virtual welfare maximizer $M^\star_t$) satisfies
--
--   $$U(t)=\sum_{i\in[n]}\langle 1-t,\gamma_i\rangle\cdot\Pr_{w_t\sim F_t}\big[i\text{ is the winner of the virtual welfare maximizer on }w_t\big],$$
--
--   where $i$ is the winner iff her virtual value $\phi_{t,i}(w_{t,i})$ is a real number, is non-negative, is maximal among the agents whose virtual value is a real number, and is strictly larger than that of every agent of smaller index.
--
--   Consequently the optimal contracts and the optimal payoff of the principal are the maximizers and the supremum of the right-hand side over $t\in\mathbb R^m_+$.
--
--   **Formalization Note.** The winner event is `vwmWins` of the mission's definitions (ties broken towards the lowest index); probabilities are `ENNReal.toReal` of the product measure.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 3.1 part (i), pp. 14–15 (PDF 15–16); proof in §C.2, pp. 33–36 (PDF 34–37). Corrected form as in the mission goal ContractMechDesigner.theorem_3_1.

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

theorem theorem_3_1_part_i :
    ∀ {n m : ℕ} (I : Instance n m), Admissible I → ∀ t : Fin m → ℝ, IsContract t →
      principalUtility I t =
        ∑ i, principalShare I t i *
          ((Measure.pi fun j => contractedLaw I t j) {w | vwmWins (contractedLaw I t) w i}).toReal := by sorry

end ContractMechDesigner
