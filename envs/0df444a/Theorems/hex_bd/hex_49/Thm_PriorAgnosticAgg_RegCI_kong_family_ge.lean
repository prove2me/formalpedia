-- Prove2me | Theorems.hex_bd.hex_49.Thm_PriorAgnosticAgg_RegCI_kong_family_ge
-- name    : PriorAgnosticAgg.RegCI_kong_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:56:41.363184+00:00
-- url     : https://prove2.me/theorems/bd49ac74-4a30-5c54-a52f-06decac63e89
-- title:
--   $\inf_{\hat\lambda\in[0,1]}R_{\mathrm{CI}}(f^{\hat\lambda}_{\mathrm{ap}})\ge0.0303$
-- statement:
--   **No tuning of Kong et al.'s aggregator reaches the Table 2 value $0.0298$ in the unknown-state setting.** For $\hat\lambda\in[0,1]$ let $f^{\hat\lambda}_{\mathrm{ap}}$ be the Kong et al. (2024) aggregator of Eqn. (7), with prior proxy $\hat\mu=(x_1+x_2)/2$:
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)}.$$
--   Let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret over all priors, all state spaces $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$ and all conditionally independent information structures (Section 2). Then
--   $$\inf_{\hat\lambda\in[0,1]}R_{\mathrm{CI}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)\ \ge\ \frac{303}{10000}=0.0303 .$$
--
--   Table 2 of the source lists Kong et al. with the grid-optimized $\hat\lambda=0.8$ at worst-case regret $0.0298$ in the unknown-state-space setting. By this theorem no $\hat\lambda\in[0,1]$ achieves that value there, so the entry must come from a different benchmark, such as the known-state setting. The comparison with the paper's aggregator is unaffected, since $f_{0.585}$ achieves $0.025512<0.0303$ (Theorem 3.2).
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator) and Table 2 (unknown-state-space setting), Section 3.2

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_kong_family_ge :
    (((303/10000 : ℝ)) : EReal) ≤
      ⨅ l ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) := by sorry
end PriorAgnosticAgg
