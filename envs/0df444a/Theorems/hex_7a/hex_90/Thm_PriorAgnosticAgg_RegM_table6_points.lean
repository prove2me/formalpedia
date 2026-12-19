-- Prove2me | Theorems.hex_7a.hex_90.Thm_PriorAgnosticAgg_RegM_table6_points
-- name    : PriorAgnosticAgg.RegM_table6_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:50:42.821048+00:00
-- url     : https://prove2.me/theorems/7a90e9e5-c817-5319-a94f-744b56de980e
-- title:
--   Certified worst-case regrets of Table 6 and tightness of Proposition 5.3
-- statement:
--   Table 6 compares aggregators in the known-marginal setting, where the aggregator may use the prior mean $\mu=\int x\,dP_1(x)$ identified from the marginal report distribution. The comparison is by worst-case regret over all state spaces and all conditionally independent information structures, $\mathrm{Reg}_{\Pi^{CI}}$. With $\mu$ so identified, this theorem certifies:
--
--   1. **Always output the prior mean** $\mu$: worst-case regret exactly $\tfrac14$ (Table 6: $0.2500$);
--   2. **Standard Bayesian** $\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}$: worst-case regret $\ge0.0404$ (Table 6: $0.0403$);
--   3. **Kong et al. (2024)** with $\hat\lambda=0.8$ and $\hat\mu=\mu$, Eqn. (7): worst-case regret $\ge0.0388$ (Table 6: $0.0389$);
--   4. **the generalized log-odds aggregator** $f_{0.656089,\,0.498268}$ of Proposition 5.3, evaluated at $\mu$: worst-case regret $\ge0.022762$.
--
--   Item 4 shows that the bound $0.0228$ of Proposition 5.3 cannot be improved below $0.022762$; the paper reports the maximum $\approx0.022763$. Items 2 and 3 show that both Bayesian-type baselines are worse than $f_{0.656089,0.498268}$ by a factor of about $1.7$.
--
--   **Formalization Note** The worst-case regret of a marginal-aware aggregator is `RegM g Instance.IsCI` in `EReal`, with `g P₁ P₂ x₁ x₂` the selected aggregation function. The identified prior mean is `∫ x, x ∂P₁`.
-- source:
--   arXiv:2604.24517v2, Table 6 and Proposition 5.3, p. 23; Definition 5.2, p. 22; Eqn. (7), p. 13

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem RegM_table6_points :
    RegM.{u} (fun P₁ _ => fun _ _ => ∫ x, x ∂P₁) Instance.IsCI = ((1 / 4 : ℝ) : EReal) ∧
    (((404 : ℝ) / 10000 : ℝ) : EReal) ≤ RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
        x₁ * x₂ * (1 - ∫ x, x ∂P₁) / (x₁ * x₂ * (1 - ∫ x, x ∂P₁) + (1 - x₁) * (1 - x₂) * ∫ x, x ∂P₁))
      Instance.IsCI ∧
    (((388 : ℝ) / 10000 : ℝ) : EReal) ≤ RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
        (1 - ∫ x, x ∂P₁) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - ∫ x, x ∂P₁) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ +
          (∫ x, x ∂P₁) ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      Instance.IsCI ∧
    ((0.022762 : ℝ) : EReal) ≤ RegM.{u} (fun P₁ _ => fAlphaGamma 0.656089 0.498268 (∫ x, x ∂P₁))
      Instance.IsCI := by sorry
end PriorAgnosticAgg
