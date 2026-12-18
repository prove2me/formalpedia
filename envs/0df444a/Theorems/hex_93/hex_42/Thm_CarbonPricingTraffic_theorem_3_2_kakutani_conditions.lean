-- Prove2me | Theorems.hex_93.hex_42.Thm_CarbonPricingTraffic_theorem_3_2_kakutani_conditions
-- name    : CarbonPricingTraffic.theorem_3_2_kakutani_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:18:25.355826+00:00
-- url     : https://prove2.me/theorems/9342a4d9-d4d2-5ea1-9e54-c623feb8c5e6
-- title:
--   Theorem 3.2 (proof): $\Gamma$ has convex values and a closed graph
-- statement:
--   Let $\mathcal P$ be a finite set of commodity–path pairs, $F^*\subseteq\mathbb R^{\mathcal P}$ (the feasible flows respecting a Pareto-minimal budget $B$), and $\tau:\mathbb R^{\mathcal P}\to\mathbb R^{\mathcal P}$ the travel time function. Consider the correspondence
--   $$
--   \Gamma(u)=\operatorname*{arg\,min}_{x\in F^*}\ \sum_{(i,p)\in\mathcal P}\tau_{i,p}(u)\,x_{i,p}.
--   $$
--
--   1. **Convex values.** If $F^*$ is convex, then $\Gamma(u)$ is convex for every $u$.
--   2. **Closed graph.** Let $\tau$ be continuous, $u_n\to u^*$ and $x_n\to x^*$. Suppose $x_n\in\Gamma(u_n)$ in the sense that $\sum\tau(u_n)\,x_n\le\sum\tau(u_n)\,y$ for every $y\in F^*$ and every $n$. Then $\sum\tau(u^*)\,x^*\le\sum\tau(u^*)\,y$ for every $y\in F^*$.
--
--   These are the convexity and closed-graph conditions of Kakutani's theorem verified in the proof of Theorem 3.2. With compactness and nonemptiness of $F^*$, they give a fixed point $u\in\Gamma(u)$, which by Claim 3.1 is an implementable flow respecting $B$.
--
--   **Formalization Note** In the closed-graph part, the membership $x^*\in F^*$ is not part of the conclusion; it follows separately from closedness of $F^*$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.2, p. 12 (verification of Kakutani's conditions)

import Mathlib

namespace CarbonPricingTraffic

/-- **Kakutani hypotheses in the proof of Theorem 3.2** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 12). For
`Γ(u) = argmin_{x ∈ F*} ∑_{(i,p)} τ_{i,p}(u) x_{i,p}`:
1. (convex values) if `F*` is convex, then `Γ(u)` is convex;
2. (closed graph) if `τ` is continuous, `u_n → u*`, `x_n → x*`, and `x_n ∈ Γ(u_n)` in the sense
   `∑ τ(u_n) x_n ≤ ∑ τ(u_n) y` for all `y ∈ F*`, then `∑ τ(u*) x* ≤ ∑ τ(u*) y` for all `y ∈ F*`. -/
theorem theorem_3_2_kakutani_conditions {P : Type} [Fintype P] (S : Set (P → ℝ))
    (τ : (P → ℝ) → P → ℝ) :
    (Convex ℝ S → ∀ u : P → ℝ,
      Convex ℝ {x | x ∈ S ∧ ∀ y ∈ S, ∑ p, τ u p * x p ≤ ∑ p, τ u p * y p}) ∧
    (Continuous τ → ∀ (u x : ℕ → P → ℝ) (us xs : P → ℝ),
      Filter.Tendsto u Filter.atTop (nhds us) → Filter.Tendsto x Filter.atTop (nhds xs) →
      (∀ n, ∀ y ∈ S, ∑ p, τ (u n) p * x n p ≤ ∑ p, τ (u n) p * y p) →
      ∀ y ∈ S, ∑ p, τ us p * xs p ≤ ∑ p, τ us p * y p) := by sorry

end CarbonPricingTraffic
