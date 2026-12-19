-- Prove2me | Theorems.hex_59.hex_f0.Thm_PriorAgnosticAgg_fAlphaGamma_admissible
-- name    : PriorAgnosticAgg.fAlphaGamma_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:36:01.308268+00:00
-- url     : https://prove2.me/theorems/59f020e8-d268-5510-97b1-b1c98e8f3675
-- title:
--   $f_{\alpha,\gamma}$ is admissible and its known-marginal worst case is attained on binary signals
-- statement:
--   **The generalized log-odds aggregators are admissible, and their known-marginal worst case is attained on binary signals.** For all $\alpha,\gamma\in\mathbb R$ and every prior mean $\mu$, the generalized log-odds function of Definition 5.2,
--   $$f_{\alpha,\gamma}^{\mu}(x_1,x_2)=\frac{1}{1+\left(\frac{\mu}{1-\mu}\right)^{\gamma}\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}\qquad(\mu,x_1,x_2\in(0,1)),$$
--   extended to the boundary by the extended log-odds convention, maps $[0,1]^2$ into $[0,1]$ and is Borel measurable. Moreover, the marginal-aware aggregator that reads off $\mu=\int x\,dP_1(x)$ from expert 1's marginal forecast distribution and applies $f^{\mu}_{\alpha,\gamma}$ (the scheme of Proposition 5.3) has the same worst-case regret over all conditionally independent structures as over binary-signal ones:
--   $$\mathrm{RegM}_{\Pi^{CI}}\big[f_{\alpha,\gamma}^{\int x\,dP_1}\big]=\mathrm{RegM}_{\Pi^{CI}\cap\{|\mathrm{supp}\,\pi_i|\le2\}}\big[f_{\alpha,\gamma}^{\int x\,dP_1}\big].$$
--
--   This is the reduction behind the numerical evaluation of Proposition 5.3 and Table 6.
--
--   **Formalization Note** `fAlphaGamma α γ μ` is the platform definition (value $0$ for $\mu\le0$, $1$ for $\mu\ge1$); `RegM` is a supremum in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 5.2 and Proposition 5.3 (pp. 22-23), Lemma 3.3 (p. 10), Table 6

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem fAlphaGamma_admissible (α γ : ℝ) :
    (∀ μ : ℝ, IsAggFn (fAlphaGamma α γ μ) ∧ Measurable (Function.uncurry (fAlphaGamma α γ μ))) ∧
      RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI
        = RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
