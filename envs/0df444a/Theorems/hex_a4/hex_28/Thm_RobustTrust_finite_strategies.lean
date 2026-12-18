-- Prove2me | Theorems.hex_a4.hex_28.Thm_RobustTrust_finite_strategies
-- name    : RobustTrust.finite_strategies
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:42:57.21295+00:00
-- url     : https://prove2.me/theorems/a4287fd1-28e4-5561-a130-9a8a34a3f121
-- title:
--   Finite types and actions: strategies are stochastic matrices
-- statement:
--   Strategies of a decision problem with finitely many types and actions are stochastic matrices.
--
--   Let the decision problem be admissible, with finite type space $\Theta$ and finite action space $A$, and write $f(\theta\mid\omega)$ for the probability of type $\theta$ in state $\omega$. Then:
--
--   1. the payoff profile of every private strategy $\hat\sigma:\Theta\to\Delta(A)$ is
--   $$w(\hat\sigma)(\omega)=\sum_{\theta}f(\theta\mid\omega)\sum_{a}u(a,\omega,\theta)\,\hat\sigma(\{a\}\mid\theta);$$
--   2. the weights $\hat\sigma(\{a\}\mid\theta)$ are nonnegative and sum to one over $a$;
--   3. every stochastic matrix $x\in\Delta(A)^\Theta$ is the weight matrix of some private strategy;
--   4. every measurable family $m\mapsto F(m)\in\Delta(A)^\Theta$ of stochastic matrices, indexed by messages $m\in\Delta(\Omega)$, is the weight matrix of some agent strategy $\sigma$, i.e. $\sigma(\{a\}\mid m,\theta)=F(m)_{\theta a}$;
--   5. the payoff mapping of every agent strategy is $g_\sigma(m)(\omega)=\sum_\theta f(\theta\mid\omega)\sum_a u(a,\omega,\theta)\,\sigma(\{a\}\mid m,\theta)$.
--
--   These facts identify the strategies of Section 5.1 (the variables $\sigma_{j\theta a}$ of program (P)) with the Markov kernels of the general model, and so let the linear-programming results be transferred to the model's value $V^*$.
--
--   **Formalization Note.** Probabilities of points are written with `Measure.real`; item 4 builds the kernel $\sum_a F(m)_{\theta a}\,\delta_a$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 5.1, p. 31 (PDF 32) (variables sigma_{j theta a} of (P)) and Appendix A.1, p. 43 (PDF 44) (payoff profile w(sigma-hat))

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem finite_strategies {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    [Fintype D.Θ] [Fintype D.A] :
    (∀ σ : PrivStrat D, payoffProfile D σ =
        fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * (σ.1 θ).real {a}) ∧
      (∀ (σ : PrivStrat D) (θ : D.Θ), (∀ a, 0 ≤ (σ.1 θ).real {a}) ∧ ∑ a, (σ.1 θ).real {a} = 1) ∧
      (∀ x : D.Θ → D.A → ℝ, (∀ θ a, 0 ≤ x θ a) → (∀ θ, ∑ a, x θ a = 1) →
        ∃ σ : PrivStrat D, ∀ θ a, (σ.1 θ).real {a} = x θ a) ∧
      (∀ F : Belief Ω → D.Θ → D.A → ℝ, Measurable F → (∀ m θ a, 0 ≤ F m θ a) →
        (∀ m θ, ∑ a, F m θ a = 1) →
        ∃ σ : AgentStrat D, ∀ m θ a, (σ.1 (m, θ)).real {a} = F m θ a) ∧
      ∀ (σ : AgentStrat D) (m : Belief Ω), stratProfile D σ m =
        fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * (σ.1 (m, θ)).real {a} := by sorry

end RobustTrust
