-- Prove2me | Theorems.hex_c3.hex_83.Thm_ContractMechDesigner_theorem_3_1_part_iii
-- name    : ContractMechDesigner.theorem_3_1_part_iii
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:23:12.337491+00:00
-- url     : https://prove2.me/theorems/c3833533-b9bb-5e46-be1e-985a2dc75487
-- title:
--   Theorem 3.1(iii): $U^*=\max_z\phi(z)\Pr[w_{\max}\ge z]$
-- statement:
--   This is part (iii) of Theorem 3.1 (optimal contract characterization), in the corrected form of the mission goal.
--
--   Let $I$ be an instance with $n\ge1$ agents that all have the same reward profile $\gamma$ ($r=\sum_j\gamma_j$) and the same contribution law $F$ satisfying Assumption 2.3, with virtual value $\phi$. Write $w_{\max}$ for the maximum of $n$ independent draws from $F$. Then:
--
--   1. some linear contract $\alpha\in[0,1]$ is optimal and attains $U^*$;
--   2. the optimal payoff is
--   $$U^*=\max_{z}\ \phi(z)\cdot\Pr[w_{\max}\ge z],$$
--   the maximum being taken over the points $z$ of $\operatorname{supp}F$ at which $\phi(z)$ is a real number, and it is attained;
--   3. every maximizer $z^\star$ of this program has the form $z^\star=(1-\alpha^\star)r+\theta$, where $\alpha^\star\in[0,1]$ is an optimal linear contract and $\theta$ is a monopoly price (a maximizer of the posted revenue $p\Pr[v\ge p]$ over the support) of the contracted law $F_{\alpha^\star}$.
--
--   This "virtual value pricing" formula is the starting point of every price-of-anarchy bound of the paper.
--
--   **Formalization Note.** $1-F^n(z)$ of the paper is read as $\Pr[w_{\max}\ge z]$ (`survival (maxLaw μ n) z`), and $\theta$ is a monopoly price, not necessarily the largest one.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 3.1 part (iii), pp. 14–15 (PDF 15–16); proof in §C.2, pp. 33–36 (PDF 34–37). Corrected form as in the mission goal ContractMechDesigner.theorem_3_1.

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

theorem theorem_3_1_part_iii :
    ∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → (∀ i, gamma I i = γ) → (∀ i, contribLaw I i = μ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      IsGreatest ((fun z => virtualValue μ z * survival (maxLaw μ n) z) '' vvDomain μ)
        (optimalPayoff I) ∧
      ∀ zStar ∈ vvDomain μ,
        (∀ z ∈ vvDomain μ, virtualValue μ z * survival (maxLaw μ n) z ≤
          virtualValue μ zStar * survival (maxLaw μ n) zStar) →
        ∃ α ∈ Icc (0 : ℝ) 1,
          (∀ t : Fin m → ℝ, IsContract t →
            principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
          ∃ θ : ℝ, (∀ i, IsRevenueMaximizer (contractedLaw I (linearContract m α) i) θ) ∧
            zStar = (1 - α) * (∑ j, γ j) + θ := by sorry

end ContractMechDesigner
