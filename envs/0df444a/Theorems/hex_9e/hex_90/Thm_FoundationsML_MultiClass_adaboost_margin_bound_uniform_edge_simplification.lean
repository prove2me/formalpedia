-- Prove2me | Theorems.hex_9e.hex_90.Thm_FoundationsML_MultiClass_adaboost_margin_bound_uniform_edge_simplification
-- name    : FoundationsML.MultiClass.adaboost_margin_bound_uniform_edge_simplification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:49:46.655951+00:00
-- url     : https://prove2.me/theorems/9e90f42e-1f70-518c-9609-2235de36bc4f
-- title:
--   AdaBoost margin bound under edge $\gamma$: $(\sqrt{(1-2\gamma)^{1-\theta}(1+2\gamma)^{1+\theta}})^T$ for $\theta\le2\gamma$, base $<1$ for $\theta\le\gamma$
-- statement:
--   This formalizes the discussion following Theorem 5 of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, Section 3, p. 15). There the AdaBoost margin bound
--   $$
--   \Pr_{(x,y)\sim S}\big[yf(x)\le\theta\big]\le2^T\prod_{t=1}^T\sqrt{\epsilon_t^{1-\theta}(1-\epsilon_t)^{1+\theta}}\qquad(11)
--   $$
--   is simplified under a uniform edge assumption.
--
--   **Setting.** Fix an edge $0<\gamma<\tfrac12$. The weighted training errors $\epsilon_1,\dots,\epsilon_T$ of the base classifiers satisfy $0\le\epsilon_t\le\tfrac12-\gamma$.
--
--   **Statement.**
--
--   1. *(Simplification.)* If $-1\le\theta\le2\gamma$, then
--   $$
--   2^T\prod_{t=1}^T\sqrt{\epsilon_t^{1-\theta}(1-\epsilon_t)^{1+\theta}}\le\Big(\sqrt{(1-2\gamma)^{1-\theta}(1+2\gamma)^{1+\theta}}\Big)^T .
--   $$
--   2. *(Exponential decay.)* If $\theta\le\gamma$, then
--   $$
--   (1-2\gamma)^{1-\theta}(1+2\gamma)^{1+\theta}<1,
--   $$
--   so for such $\theta$ the right-hand side of item 1 decreases exponentially fast in $T$.
--   3. *(The simplification needs a restriction on $\theta$.)* At $\theta=1$ it fails: with $T=1$ and $\epsilon_1=0$ the left-hand side is $2$, while the right-hand side is $1+2\gamma<2$.
--
--   The paper states the simplification without restricting $\theta$, which Theorem 5 allows to be arbitrary. The bound holds precisely when $\tfrac12-\gamma$ does not exceed the maximizer $(1-\theta)/2$ of $\epsilon\mapsto\epsilon^{1-\theta}(1-\epsilon)^{1+\theta}$, that is, when $\theta\le2\gamma$. This covers the regime $\theta<\gamma$ in which the paper uses it.
--
--   **Formalization Note.** Powers with real exponents are `Real.rpow`, with the convention $0^0=1$. The counterexample in item 3 is stated with $\theta=1$ written as $1-1$ and $1+1$ in the exponents.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 3, discussion following Theorem 5, p. 15 (simplification of Eq. (11) when eps_t <= 1/2 - gamma, and the claim that the base is < 1 when theta < gamma); the simplification is proved under the additional hypothesis -1 <= theta <= 2 gamma and shown to fail at theta = 1

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_margin_bound_uniform_edge_simplification (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∀ (T : ℕ) (ε : Fin T → ℝ) (θ : ℝ), (∀ t, 0 ≤ ε t ∧ ε t ≤ 1 / 2 - γ) → -1 ≤ θ → θ ≤ 2 * γ →
      2 ^ T * ∏ t, Real.sqrt (ε t ^ (1 - θ) * (1 - ε t) ^ (1 + θ)) ≤
        Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) ^ T) ∧
    (∀ θ : ℝ, θ ≤ γ → (1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ) < 1) ∧
    (∃ ε : Fin 1 → ℝ, (∀ t, 0 ≤ ε t ∧ ε t ≤ 1 / 2 - γ) ∧
      Real.sqrt ((1 - 2 * γ) ^ (1 - 1 : ℝ) * (1 + 2 * γ) ^ (1 + 1 : ℝ)) ^ 1 <
        2 ^ 1 * ∏ t, Real.sqrt (ε t ^ (1 - 1 : ℝ) * (1 - ε t) ^ (1 + 1 : ℝ))) := by sorry

end FoundationsML.MultiClass
