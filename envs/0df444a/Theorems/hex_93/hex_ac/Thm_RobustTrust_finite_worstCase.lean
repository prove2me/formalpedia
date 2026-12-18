-- Prove2me | Theorems.hex_93.hex_ac.Thm_RobustTrust_finite_worstCase
-- name    : RobustTrust.finite_worstCase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:35.314734+00:00
-- url     : https://prove2.me/theorems/93ace9d9-c8bf-54a8-a4fd-674486cd6907
-- title:
--   Guaranteed payoff $V(\sigma)$ for finitely supported advice
-- statement:
--   The agent's guaranteed payoff when the adviser's posterior has finite support.
--
--   Let the decision problem be admissible, and let $\sigma$ be an agent strategy with payoff mapping $g_\sigma(m)=w(\hat\sigma(m))$. Then:
--
--   1. $g_\sigma:\Delta(\Omega)\to\mathbb R^\Omega$ is measurable;
--   2. it is bounded by the integrable envelope: $|g_\sigma(m)(\omega)|\le\int_\Theta\sup_{a\in A}|u(a,\omega,\theta)|\,f(d\theta\mid\omega)$ for every message $m$ and state $\omega$;
--   3. if the adviser's posterior takes the values $\mu_1,\dots,\mu_I$ with weights $\tau_i\ge0$, i.e. $\tau=\sum_i\tau_i\delta_{\mu_i}$, then for every $\alpha\in[0,1]$
--   $$V(\sigma)=\inf_{\beta}V(\beta,\sigma)=\sum_{i}\tau_i\Big[\alpha\,\mu_i\cdot g_\sigma(\mu_i)+(1-\alpha)\inf_{m\in\Delta(\Omega)}\mu_i\cdot g_\sigma(m)\Big].$$
--
--   The infimum in item 3 ranges over all messages in $\Delta(\Omega)$, because the misaligned adviser may send any message. This is the finite-support case of the first formula of Lemma 3, and it identifies the model's value with the objective of the primal program (P) of Section 5.1.
--
--   **Formalization Note.** The weights need not sum to one and the $\mu_i$ need not be distinct; $\tau$ is `finiteTau`.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 3, p. 45 (PDF 46), first formula and footnote 27, specialized to finite support as in Section 5.1, p. 32 (PDF 33): U_i = min_j sum u_{i theta a} sigma_{j theta a}

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem finite_worstCase {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    (∀ σ : AgentStrat D, Measurable (stratProfile D σ)) ∧
      (∀ (σ : AgentStrat D) (m : Belief Ω) (ω : Ω),
        |stratProfile D σ m ω| ≤ ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω)) ∧
      ∀ {I : ℕ} (μs : Fin I → Belief Ω) (τw : Fin I → ℝ), (∀ i, 0 ≤ τw i) →
        ∀ α ∈ Icc (0 : ℝ) 1, ∀ σ : AgentStrat D,
          worstCase D (finiteTau μs τw) α σ =
            ∑ i, τw i * (α * dot (μs i).1 (stratProfile D σ (μs i)) +
              (1 - α) * ⨅ m, dot (μs i).1 (stratProfile D σ m)) := by sorry

end RobustTrust
