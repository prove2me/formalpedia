-- Prove2me | Theorems.hex_a8.hex_e2.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_market_equilibrium
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_market_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:34:11.827035+00:00
-- url     : https://prove2.me/theorems/a8e2c689-1999-5962-b5be-fa3b271ea694
-- title:
--   Corollary 4.3 with complementary slackness: market equilibria for $B/(1-\beta(d))$
-- statement:
--   Consider a single externality class with edge-separable polynomial externalities: for edges $e\in E$ with incidence $\delta_{e,(i,p)}\ge0$ and edge loads $x_e=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$,
--   $$
--   g_{i,p}(x)=\sum_{e}\delta_{e,(i,p)}\sum_{\kappa\in K}a_{\kappa,e}\,x_e^{\kappa},\qquad a_{\kappa,e}\ge0,\quad 0\le\kappa\le d .
--   $$
--   Let the travel time function $\tau$ be continuous on $F$, and let the budget $B$ be strictly feasible: some $y\in F$ has $G(y)<B$. Write $\beta(d)$ for the smoothness constant of Correa et al. (so that every such $g$ is $(1,\beta(d))$-smooth). Then there are a price $\lambda\ge0$ and a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ with
--   $$
--   G(x)\le\frac{B}{1-\beta(d)}\qquad\text{and}\qquad\lambda\Bigl(G(x)-\frac{B}{1-\beta(d)}\Bigr)=0 .
--   $$
--
--   Statement 1 of Corollary 4.3 says the relaxed budget $B/(1-\beta(d))$ is implementable. This version adds complementary slackness: the price is positive only when the relaxed budget is exhausted, as in a market equilibrium of a tradable credit scheme with $B/(1-\beta(d))$ credits.
--
--   **Formalization Note.** The externality function is written directly in Lean as the edge-separable sum above; `betaFn d` is $\beta(d)$.
-- source:
--   Strengthening of Corollary 4.3, statement 1 (p. 23) of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, to market equilibria (Section 5.3, pp. 33-34)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities: market equilibria for the budget `B / (1 - β(d))`**
(Corollary 4.3, statement 1, of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, p. 23, strengthened by complementary slackness as in the
market equilibria of Section 5.3, pp. 33–34). Let `τ` be continuous and let the single externality
class be edge-separable polynomial, `g_{(i,p)}(x) = ∑_{e ∈ p} ∑_{κ ∈ K} a_{κ,e} x_e^κ` with
`a ≥ 0` and degrees `0 ≤ κ ≤ d`. If `B` is strictly feasible, then there are a price `λ ≥ 0` and
`x ∈ WE(λ)` with `G(x) ≤ B / (1 - β(d))` and `λ · (G(x) - B / (1 - β(d))) = 0`. -/
theorem corollary_4_3_polynomial_market_equilibrium (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) (B : ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B) y) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤ B / (1 - betaFn d) ∧
      t * (Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x - B / (1 - betaFn d)) = 0 := by sorry

end CarbonPricingTraffic
