-- Prove2me | Theorems.hex_a6.hex_b9.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_factor_exact
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_factor_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:03:29.461354+00:00
-- url     : https://prove2.me/theorems/a6b97845-9a53-50fd-8cf7-699a74477cea
-- title:
--   Polynomial externalities: $\mathrm{PoS}=\sigma=R=1/(1-\beta(d))$
-- statement:
--   For $d>0$, let $\mathcal C_d$ be the class (over all instances) of separable externality functions that are polynomial in the edge loads with degrees in $[0,d]$:
--   $$
--   c_k(x)=\sum_{\kappa\in K}\sum_{e\in E}\delta_{e,k}\,a_{\kappa,e}\,\ell_e(x)^{\kappa},\qquad \ell_e(x)=\sum_l\delta_{e,l}x_l,
--   $$
--   with $\delta\ge0$, $a\ge0$, and $K\subseteq[0,d]$ finite. Let $\beta(d)=d/(d+1)^{(d+1)/d}$. Then
--   $$
--   \mathrm{PoS}(\mathcal C_d)\;=\;\sigma(\mathcal C_d)\;=\;R(\mathcal C_d)\;=\;\frac1{1-\beta(d)} .
--   $$
--   Here PoS is the price of stability, $\sigma$ the implementability factor, and $R$ the smoothness bound of Section 3.2.
--
--   So the relaxation factor $1/(1-\beta(d))$ of Corollary 4.3(1) is optimal for polynomial externalities of degree $d$: no smaller factor makes every strictly feasible budget implementable for all instances. For $d=1$ the value is $4/3$, and it grows like $d/\log d$. The lower bound comes from Pigou's network with link costs $x^d$ and $1$, whose optimum is $1-\beta(d)$ while the equilibrium costs $1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (pp. 14-17: Corollary 3.2, Proposition 3.1, the chain PoS <= sigma <= R), and Corollary 4.3 with its proof (p. 23)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Polynomial externalities: `PoS = σ = R = 1/(1 − β(d))`** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2, pp. 14–17: Corollary 3.2,
Proposition 3.1 and the chain `PoS(C) ≤ σ(C) ≤ R(C)`, with the smoothness step of the proof of
Corollary 4.3, p. 23). For `d > 0` let `C_d` be the class of separable externality functions that are
polynomial in the edge loads with degrees in `[0, d]` (as in `corollary_4_3_polynomial_factor`). Then
its price of stability, its implementability factor and its smoothness bound all equal
`1/(1 − β(d))`, `β(d) = d/(d+1)^{(d+1)/d}`. -/
theorem corollary_4_3_polynomial_factor_exact (d : ℝ) (hd : 0 < d) :
    let C : FunctionClass := fun N c => ∃ (E : Type) (_ : Fintype E) (δ : E → N.Path → ℝ)
        (K : Finset ℝ) (a : ℝ → E → ℝ), (∀ e k, 0 ≤ δ e k) ∧ (∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) ∧
        (∀ κ e, 0 ≤ a κ e) ∧
        c = fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)
    priceOfStability C = ENNReal.ofReal (1 / (1 - betaFn d)) ∧
      implementabilityFactor C = ENNReal.ofReal (1 / (1 - betaFn d)) ∧
      smoothnessBound C = ENNReal.ofReal (1 / (1 - betaFn d)) := by sorry

end CarbonPricingTraffic
