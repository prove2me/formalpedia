-- Prove2me | Theorems.hex_ae.hex_4b.Thm_ContractMechDesigner_theorem_4_2_lower
-- name    : ContractMechDesigner.theorem_4_2_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:46:20.229493+00:00
-- url     : https://prove2.me/theorems/ae4b044f-2183-5ed2-8444-38368676259a
-- title:
--   Theorem 4.2 lower bounds: PoDM $\ge e - \varepsilon$, PoA $\ge e^2 - \varepsilon$ (Example C.4)
-- statement:
--   **Tightness of Theorem 4.2.** For every $\varepsilon > 0$ there are instances with identical expected rewards $r$ and i.i.d. contributions whose law $F$ satisfies Assumption 2.3 and has a monotone hazard rate, such that, writing $U^*$ for the principal's optimal payoff, $U_{sb}$ for the second-best and $U_{fb}$ for the first-best benchmark:
--
--   1. some instance (with $n \ge 1$ agents) has $U_{sb} \ge (e - \varepsilon)\, U^*$;
--   2. some instance (with $n \ge 1$ agents) has $U_{fb} \ge (e^2 - \varepsilon)\, U^*$;
--   3. some instance with a single agent ($n = 1$) has $U_{sb} \ge (e - \varepsilon)\, U^*$.
--
--   Together with the upper bounds of Theorem 4.2 this shows that the PoDM is at least $e$, that the PoA bound $e^2$ is tight, and that the single-agent PoDM bound $e$ is tight. The paper obtains these lower bounds from Example C.4, a truncated exponential contribution law (pp. 42 and 45–46).
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.2, p. 19 (PDF 20); proof in §C.4, pp. 42–45 (PDF 43–46)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem theorem_4_2_lower :
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * optimalPayoff I ≤ secondBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        0 < n ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 2 - ε) * optimalPayoff I ≤ firstBest μ n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (I : Instance n m) (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        n = 1 ∧ Assumption23 μ ∧ IsMHR μ ∧ (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧
        (Real.exp 1 - ε) * optimalPayoff I ≤ secondBest μ n) := by sorry
end ContractMechDesigner
