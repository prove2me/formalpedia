-- Prove2me | Theorems.hex_ae.hex_1f.Thm_PriorAgnosticAgg_Reg_known01_kong_family_ge
-- name    : PriorAgnosticAgg.Reg_known01_kong_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:33.629034+00:00
-- url     : https://prove2.me/theorems/ae1f0afb-425e-5e50-a0ea-aca75ee1b052
-- title:
--   Known $\{0,1\}$: $\inf_{\hat\lambda\le1}R(f^{\hat\lambda}_{\mathrm{ap}})\ge0.02599$
-- statement:
--   **In the known-state setting, tuning Kong et al.'s aggregator cannot beat about $0.026$.** For $\hat\lambda\le1$ let $f^{\hat\lambda}_{\mathrm{ap}}$ be the Kong et al. (2024) aggregator of Eqn. (7) with prior proxy $\hat\mu=(x_1+x_2)/2$. Let $R_{\{0,1\}}(f)$ be its worst-case expected squared regret over all priors and all conditionally independent information structures on the known state space $\Theta=\{0,1\}$. Then
--   $$\inf_{\hat\lambda\le1}R_{\{0,1\}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)\ \ge\ \frac{2599}{100000}=0.02599 .$$
--
--   The source reports (Section 3.2 and Table 4) that in this benchmark the optimal parameter is $\hat\lambda=1$, where the rule degenerates to the Average Prior method with worst-case regret $0.0260$. This theorem gives the matching lower bound for the whole family $\hat\lambda\in[0,1]$ and beyond. The family therefore stays at least $3.4\cdot10^{-3}$ above the log-odds aggregator $f_{0.5168}$ of Proposition 3.5, whose regret is $0.022599$.
--
--   **Formalization Note** The class is `fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1`, as in `proposition_3_5`; the infimum is over `l ∈ Set.Iic 1`.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator), Section 3.2 paragraph "Compare to other aggregation schemes" and Table 4 (known state space {0,1})

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg_known01_kong_family_ge :
    (((2599/100000 : ℝ)) : EReal) ≤
      ⨅ l ∈ Set.Iic (1:ℝ), Reg.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
