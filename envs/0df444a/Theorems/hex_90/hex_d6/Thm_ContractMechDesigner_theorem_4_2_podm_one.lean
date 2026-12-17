-- Prove2me | Theorems.hex_90.hex_d6.Thm_ContractMechDesigner_theorem_4_2_podm_one
-- name    : ContractMechDesigner.theorem_4_2_podm_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:46:18.663019+00:00
-- url     : https://prove2.me/theorems/90d68590-a532-5303-a23a-fa105d59fc06
-- title:
--   MHR, one agent: $U_{sb} \le e\, U^*$ (Theorem 4.2, PoDM for $n=1$)
-- statement:
--   Consider $n \ge 1$ agents with identical expected rewards $r$ whose contributions $w_i = r - c_i$ are i.i.d. with law $F$, where $F$ satisfies Assumption 2.3 and has a monotone (non-decreasing) hazard rate. Write $\phi$ for the virtual value of $F$, $U^*$ for the principal's optimal payoff over all contracts $t \in \mathbb R^m_{\ge 0}$, $U_{sb} = \mathbb E_{w\sim F^{\otimes n}}[\max_i \phi(w_i)^+]$ for the second-best benchmark, and $U_{fb} = \mathbb E_{w\sim F^{\otimes n}}[(\max_i w_i)^+]$ for the first-best benchmark.
--
--   **Single agent.** If $n = 1$, then
--
--   $$
--   U_{sb} \;\le\; e\, U^*.
--   $$
--
--   This is the upper-bound half of the statement "if $n = 1$, the tight PoDM is $e$" in Theorem 4.2. With one agent the second-best benchmark is the monopoly revenue $\theta(1-F(\theta))$ of the contribution law, which the principal recovers up to a factor $e$ with a linear contract.
--
--   **Formalization Note.** The hypothesis $0 < n$ is kept for uniformity with the other parts of Theorem 4.2; the conclusion is only asserted when $n = 1$.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.2, p. 19 (PDF 20); proof in §C.4, pp. 42–45 (PDF 43–46)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem theorem_4_2_podm_one :
    ∀ {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      n = 1 → secondBest μ n ≤ Real.exp 1 * optimalPayoff I := by sorry
end ContractMechDesigner
