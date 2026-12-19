-- Prove2me | Theorems.hex_7f.hex_58.Thm_PriorAgnosticAgg_Reg_kong_half_ge
-- name    : PriorAgnosticAgg.Reg_kong_half_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:22:29.169198+00:00
-- url     : https://prove2.me/theorems/7f58acb7-0a11-5109-be22-f0be0d58f525
-- title:
--   Kong et al. at $\hat\lambda=0.5$: worst-case regret $\ge0.04179$ (Tables 2 and 6 grid point)
-- statement:
--   At the grid point $\hat\lambda=0.5$ of the paper's search over the Kong et al. (2024) family (Eqn. (7)), the aggregator coincides with naive log-odds pooling $f_1$ on the open square, whatever the prior proxy. This theorem certifies that its worst-case regret is large in both settings considered by the paper:
--
--   1. with the prior proxy $\hat\mu=\frac{x_1+x_2}{2}$ (unknown-state setting, Table 2): $\mathrm{Reg}_{\Pi^{CI}}\big[f^{0.5}_{ap}\big]\ge0.04179$;
--   2. with the true prior mean $\hat\mu=\mu=\int x\,dP_1(x)$ identified from the marginal report distribution (known-marginal setting, Table 6): the worst-case regret over all conditionally independent structures is $\ge0.04179$.
--
--   Both values exceed those of the tuned choice $\hat\lambda=0.8$ (about $0.03$–$0.04$), consistent with the grid search selecting $\hat\lambda=0.8$. They are far above the proposed aggregators' $0.025512$ (Theorem 3.2) and $0.022763$ (Proposition 5.3).
--
--   **Formalization Note** $\mathrm{Reg}_{\Pi^{CI}}$ is `RegCI`, and the known-marginal worst-case regret is `RegM g Instance.IsCI`, both in `EReal`. The witness is the structure with states $\{0.29,1\}$, prior $\tfrac{14}{25}$, and both experts with $\Pr[\mathrm H\mid\theta_1]=0.21$, $\Pr[\mathrm H\mid\theta_2]=1$.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) and the grid search over λ (step 0.1), p. 13 (Table 2); Table 6, p. 23

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem Reg_kong_half_ge :
    ((0.04179 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))) ∧
    ((0.04179 : ℝ) : EReal) ≤ RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
        (1 - ∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - ∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ +
          (∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))) Instance.IsCI := by sorry
end PriorAgnosticAgg
