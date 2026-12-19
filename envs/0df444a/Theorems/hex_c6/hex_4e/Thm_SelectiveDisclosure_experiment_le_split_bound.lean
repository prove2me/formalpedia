-- Prove2me | Theorems.hex_c6.hex_4e.Thm_SelectiveDisclosure_experiment_le_split_bound
-- name    : SelectiveDisclosure.experiment_le_split_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:09.985328+00:00
-- url     : https://prove2.me/theorems/c64ed90c-56c6-5906-b22f-49a0a4a60d4a
-- title:
--   Countable Jensen: finite-split bounds extend to all experiments
-- statement:
--   This is the countable-outcome Jensen step behind the ex-ante optimality argument in the equilibrium construction for Theorem 3 (Appendix G).
--
--   Let $\Theta$ be a finite state space, $\Delta(\Theta)$ the probability simplex, and $W:\Delta(\Theta)\to\mathbb R$ a function bounded by $B$ on $\Delta(\Theta)$. Fix a prior $\mu\in\Delta(\Theta)$ and a constant $C$, and suppose every finite Bayes-plausible split of $\mu$ averages at most $C$: whenever $w_1,\dots,w_n\ge0$ with $\sum_i w_i=1$ and $b_1,\dots,b_n\in\Delta(\Theta)$ with $\sum_i w_i b_i=\mu$,
--
--   $$\sum_{i=1}^n w_i\,W(b_i)\ \le\ C .$$
--
--   Let $e$ be an experiment with outcomes $s\in\mathbb N$, where $e(\theta)$ is the outcome distribution in state $\theta$. Write $P(s)=\sum_\theta \mu(\theta)\,e(\theta)(s)$ for the probability of outcome $s$ and $\pi_s$ for the Bayesian posterior after $s$. Then
--
--   $$\sum_{s\in\mathbb N} P(s)\,W(\pi_s)\ \le\ C .$$
--
--   Because experiments may have infinitely many outcomes, this inequality does not follow from the finite definition of the bound. It shows that a value function whose finite concavification at the prior is attained bounds the payoff of every experiment, including experiments with countably many outcomes.
--
--   **Formalization Note** The outcome probability is written out as $\sum_\theta \mu(\theta)\,e(\theta)(s)$ (with the real-valued `toReal` of the PMF weights); the posterior is the platform's `postOf`.
-- source:
--   Dai, Fudenberg, Pei (2026), Bayesian Persuasion with Selective Disclosure, Appendix G, proof of Theorem 3 (ex-ante optimality of the initial experiment via concavification)

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

/-- If every finite Bayes-plausible split of `μ` gives `W` an average of at most `C`, then so does
every experiment (with countably many outcomes), provided `W` is bounded on the simplex. -/
theorem experiment_le_split_bound {Θ : Type*} [Fintype Θ] (W : (Θ → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ q ∈ stdSimplex ℝ Θ, |W q| ≤ B) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {C : ℝ}
    (hC : ∀ (n : ℕ) (w : Fin n → ℝ) (b : Fin n → Θ → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i, b i ∈ stdSimplex ℝ Θ) → (∀ θ, ∑ i, w i * b i θ = μ θ) → ∑ i, w i * W (b i) ≤ C)
    (e : Experiment Θ) :
    ∑' s, (∑ θ, μ θ * (e θ s).toReal) * W (postOf μ e s) ≤ C := by
  sorry

end SelectiveDisclosure
