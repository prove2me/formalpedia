-- Prove2me | Theorems.hex_7e.hex_c2.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_model_admissible
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_model_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:29.18018+00:00
-- url     : https://prove2.me/theorems/7ec2a488-17b1-58e4-9564-beacf624f46d
-- title:
--   The likelihood uncertainty model (13.2.1) is a nonempty closed subset of the simplex
-- statement:
--   The likelihood uncertainty model (13.2.1) of Section 13.2.1 satisfies the standing assumptions of the robust Bellman recursion whenever the uncertainty level is nonnegative: it is a nonempty closed subset of the probability simplex.
--
--   Let $q\in\Delta_n$ be a reference distribution, for example the maximum-likelihood estimate of Example 13.2.1, with $q(j)>0$ for all $j$. For $\rho\in\mathbb R$, the likelihood model is
--
--   $$
--   \mathcal P(\rho)=\Big\{p\in\Delta_n,\ p>0:\ L(p)=\sum_{j=1}^nq(j)\ln\frac{q(j)}{p(j)}\le\rho\Big\}.
--   $$
--
--   Then:
--
--   1. $L(p)\ge0$ for every $p\in\Delta_n$ with $p>0$, so $\mathcal P(\rho)=\emptyset$ when $\rho<0$;
--   2. if $\rho\ge0$, then $q\in\mathcal P(\rho)$;
--   3. $\mathcal P(\rho)$ is closed in $\mathbb R^n$;
--   4. $\mathcal P(\rho)\subseteq\Delta_n$.
--
--   Closedness is not automatic, because $L$ is only defined on the open simplex. It holds because the constraint $L(p)\le\rho$ keeps every coordinate away from zero: $p(j)\ge q(j)e^{-(\rho+1)/q(j)}$. So for $\rho\ge0$ the likelihood model is an admissible uncertainty set $\mathcal P^a_{ti}$ in the sense of Section 13.2.1, and Theorem 13.3.1 applies to it.
--
--   **Formalization Note.** The value $L(p)=+\infty$ for $p$ on the boundary of the simplex is modelled by requiring $p>0$ explicitly, since Lean sets $\ln0=0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 'Uncertainty Models', item (c) likelihood model (13.2.1), Example 13.2.1, and the standing assumption that the sets P^a_{ti} are nonempty and closed, pp. 347-348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_model_admissible {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ : ℝ) :
    let S : Set (Fin n → ℝ) := {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) ≤ ρ}
    (∀ p ∈ stdSimplex ℝ (Fin n), (∀ j, 0 < p j) → 0 ≤ ∑ j, q j * Real.log (q j / p j)) ∧
      (0 ≤ ρ → q ∈ S) ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
