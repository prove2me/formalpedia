-- Prove2me | Theorems.hex_cc.hex_24.Thm_PriorAgnosticAgg_RegGen_heuristic_prior_ge
-- name    : PriorAgnosticAgg.RegGen_heuristic_prior_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:14:48.170697+00:00
-- url     : https://prove2.me/theorems/cc246b8c-b177-5a5d-ba4f-c1c1e5f55c1d
-- title:
--   Heuristic Prior on general structures: $R_{\mathrm{Gen}}\ge0.2567>1/4$
-- statement:
--   **The Heuristic Prior aggregator is not minimax-optimal on general information structures.** Let $f_{\mathrm{HP}}$ be the Heuristic Prior aggregator of Arieli et al. (2018) listed in Tables 2 and 4. It outputs the Bayesian forecast $g(\hat p,x_1,x_2)$ for conditionally independent experts under the prior estimate
--   $$\hat p(x_1,x_2)=0.49\,(x_1+x_2)+0.02\cdot\mathbb 1[x_1+x_2>1],\qquad g(\mu,x_1,x_2)=\frac{(1-\mu)x_1x_2}{(1-\mu)x_1x_2+\mu(1-x_1)(1-x_2)} .$$
--   Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast over all state spaces, priors and information structures (Section 4.2). Let $R^{\{0,1\}}_{\mathrm{Gen}}(f)$ be the same with the state space fixed to $\{0,1\}$. Then
--   $$R_{\mathrm{Gen}}(f_{\mathrm{HP}})\ \ge\ R^{\{0,1\}}_{\mathrm{Gen}}(f_{\mathrm{HP}})\ \ge\ 0.2567\ >\ \frac14=R_{\mathrm{Gen}}(f_{1/2}).$$
--
--   By Corollary 4.2 the minimax value over general structures is $\tfrac14$. It is attained by the constant $\tfrac12$, by every linear pool, and by the geometric pooling of odds $f_{1/2}$. The discontinuity of the heuristic prior estimate at $x_1+x_2=1$ costs about $0.0068$ above this value. Numerically, $0.2568$ is the worst case over three-signal structures.
--
--   **Formalization Note** The aggregator is written out as a Lean lambda, identical to the one used for the Heuristic Prior lower bound on conditionally independent structures. `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)` and `RegGen f` are the platform's worst-case regrets, valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Tables 2 and 4 (Heuristic Prior aggregator of Arieli et al. 2018, ep(x1,x2) = 0.49(x1+x2) + 0.02*1[x1+x2>1]) and Corollary 4.2 (general information structures, minimax value 1/4)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_heuristic_prior_ge :
    ((2567 / 10000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ : ℝ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((2567 / 10000 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ : ℝ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) ∧
    RegGen.{u} (fAlpha (1/2)) < RegGen.{u} (fun x₁ x₂ : ℝ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) := by sorry
end PriorAgnosticAgg
