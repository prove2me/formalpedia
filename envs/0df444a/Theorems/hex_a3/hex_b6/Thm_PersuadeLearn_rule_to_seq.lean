-- Prove2me | Theorems.hex_a3.hex_b6.Thm_PersuadeLearn_rule_to_seq
-- name    : PersuadeLearn.rule_to_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:27:18.908487+00:00
-- url     : https://prove2.me/theorems/a3b612a3-447c-5380-89ec-2536f9ed27f7
-- title:
--   Lemma 1 (first half): a stopping rule induces the mass-elimination recursion
-- statement:
--   Let $X_1, X_2, \dots$ be the Markovian belief martingale on $[0,1]$ with $X_1 \sim \mu_1$ and $X_{t+1} \mid (X_1,\dots,X_t) \sim \sigma_t(X_t)$, realized on path space by the Ionescu–Tulcea path law $P$. Let $\tau$ be a randomized, history-dependent stopping rule with horizon $T \in \mathbb N \cup \{\infty\}$: in each period $t$ it stops with probability $\tau_t(X_1,\dots,X_t) \in [0,1]$, where $\tau_t$ is measurable. Write
--
--   $$\mu_t = P_{X_t}[\,\cdot \mid \tau \ge t]\,P[\tau \ge t], \qquad \nu_t = P_{X_t}[\,\cdot \mid \tau = t]\,P[\tau = t]$$
--
--   for the law of $X_t$ on the events $\{\tau \ge t\}$ and $\{\tau = t\}$. Then
--
--   1. $\mu_1 = \mu_1$ is the initial law (nothing has been stopped before period 1);
--   2. $\nu_t \le \mu_t$ setwise for every period $1 \le t \le T$;
--   3. $\mu_{t+1} = \sigma_t \circ (\mu_t - \nu_t)$ for every $t \ge 1$ with $t + 1 \le T$.
--
--   This is the first half of Lemma 1: it shows that every stopping rule defines a sequence of measures obeying the recursive constraints of the mass-elimination reformulation (the incentive constraint is not needed here). Neither the martingale property of the kernels nor any constraint on $\tau$ beyond being a stopping rule is used.
--
--   **Formalization Note.** $\mu_t$ and $\nu_t$ are `contLaw` and `stopLaw`: the push-forward under $X_t$ of the path law weighted by the survival probability $\prod_{s<t}(1-\tau_s)$, respectively by $\prod_{s<t}(1-\tau_s)\,\tau_t$.
-- source:
--   Arieli, Babichenko, Shaiderman, Shi, Persuading while Learning, arXiv:2407.13964v1, Appendix A, proof of Lemma 1, p. 31 (first paragraph: 'any stopping rule defines the above sequences of measures').

import Mathlib
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

theorem rule_to_seq (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (τ : ℕ → (ℕ → Belief) → ℝ) (hτ : IsStoppingRule T τ) :
    contLaw μ₁ σ τ 1 = μ₁ ∧
      (∀ t, InHorizon T t → stopLaw μ₁ σ τ t ≤ contLaw μ₁ σ τ t) ∧
      ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T →
        contLaw μ₁ σ τ (t + 1) = (contLaw μ₁ σ τ t - stopLaw μ₁ σ τ t).bind (σ t) := by sorry

end PersuadeLearn
