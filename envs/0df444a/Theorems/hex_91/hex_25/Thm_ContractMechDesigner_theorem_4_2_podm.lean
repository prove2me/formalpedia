-- Prove2me | Theorems.hex_91.hex_25.Thm_ContractMechDesigner_theorem_4_2_podm
-- name    : ContractMechDesigner.theorem_4_2_podm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:46:18.24083+00:00
-- url     : https://prove2.me/theorems/91259251-3b51-58d7-84cd-503f4547c7a5
-- title:
--   MHR, identical rewards: $U_{sb} \le 3.033\, U^*$ (Theorem 4.2, PoDM upper bound)
-- statement:
--   Consider $n \ge 1$ agents with identical expected rewards $r$ whose contributions $w_i = r - c_i$ are i.i.d. with law $F$, where $F$ satisfies Assumption 2.3 and has a monotone (non-decreasing) hazard rate. Write $\phi$ for the virtual value of $F$, $U^*$ for the principal's optimal payoff over all contracts $t \in \mathbb R^m_{\ge 0}$, $U_{sb} = \mathbb E_{w\sim F^{\otimes n}}[\max_i \phi(w_i)^+]$ for the second-best benchmark, and $U_{fb} = \mathbb E_{w\sim F^{\otimes n}}[(\max_i w_i)^+]$ for the first-best benchmark.
--
--   **Upper bound on the price of delegated mechanism.** For every $n \ge 1$ and every such instance,
--
--   $$
--   U_{sb} \;\le\; 3.033\, U^*.
--   $$
--
--   This is the upper-bound half of the statement "the tight PoDM is in $[e, 3.033]$" in Theorem 4.2. The constant $3.033$ is the one printed in the paper, whose argument combines Lemma C.12 with the numerical ratios of Jin et al. (2019) tabulated in Table 3 (p. 45).
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.2, p. 19 (PDF 20); proof in §C.4, pp. 42–45 (PDF 43–46)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem theorem_4_2_podm :
    ∀ {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      secondBest μ n ≤ 3.033 * optimalPayoff I := by sorry
end ContractMechDesigner
