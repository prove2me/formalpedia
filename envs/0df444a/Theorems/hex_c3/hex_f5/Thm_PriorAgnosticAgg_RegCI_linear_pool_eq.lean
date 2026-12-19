-- Prove2me | Theorems.hex_c3.hex_f5.Thm_PriorAgnosticAgg_RegCI_linear_pool_eq
-- name    : PriorAgnosticAgg.RegCI_linear_pool_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:00.116574+00:00
-- url     : https://prove2.me/theorems/c3f53001-32b9-56fc-a87e-b1db3bfac372
-- title:
--   Linear pools: $R_{\mathrm{CI}}(wx_1+(1-w)x_2)=\max(w,1-w)^2/4$
-- statement:
--   **Exact worst-case regret of every linear opinion pool.** For $w\in[0,1]$ let $f_w(x_1,x_2)=wx_1+(1-w)x_2$. Let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret against the omniscient Bayesian forecast, over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all conditionally independent information structures (Section 2). Let $R^{\{0,1\}}_{\mathrm{CI}}(f)$ be the same quantity with the state space fixed to $\{0,1\}$. Then
--   $$R_{\mathrm{CI}}(f_w)=R^{\{0,1\}}_{\mathrm{CI}}(f_w)=\frac{\max(w,1-w)^2}{4}.$$
--
--   This generalizes the simple-averaging entries ($0.0625$) of Tables 2 and 4. Among linear pools the minimax weight is $w=\tfrac12$, and every other weight is strictly worse. Knowing the state space never helps a linear pool. Even the best linear pool ($\tfrac1{16}$) is far from Theorem 3.2's $0.025512$, which quantifies the gain from the nonlinear log-odds aggregator $f_\alpha$.
--
--   **Formalization Note** `RegCI f` and `Reg f P` are the platform's worst-case regrets over conditionally independent instances (respectively those with $\theta_1=0$, $\theta_2=1$), valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Section 3.3 and Tables 2/4 (Simple Averaging baseline); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π)); linear opinion pools (Section 1, 'linear pooling')

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_linear_pool_eq (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    RegCI.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((max w (1 - w) ^ 2 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
