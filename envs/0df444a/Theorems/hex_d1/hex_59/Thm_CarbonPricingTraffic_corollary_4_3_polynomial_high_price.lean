-- Prove2me | Theorems.hex_d1.hex_59.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_high_price
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_high_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:33:48.27942+00:00
-- url     : https://prove2.me/theorems/d15918dd-04ea-58c3-aea8-6f1ddfd72ea3
-- title:
--   Polynomial edge externalities: high prices achieve $B_{\min}/(1-\beta(d))+\varepsilon$
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$, and consider a single externality class that is separable and polynomial in the edge loads $\ell_e(x)=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$ ($\delta\ge0$):
--   $$
--   g_{i,p}(x)=\sum_{\kappa\in K}\sum_e\delta_{e,(i,p)}\,a_{\kappa,e}\,\ell_e(x)^{\kappa},
--   $$
--   where $K\subseteq[0,d]$ is a finite set of degrees, $d\ge0$, and $a_{\kappa,e}\ge0$. Let $\beta(0)=0$ and $\beta(d)=d/(d+1)^{(d+1)/d}$ for $d>0$.
--
--   Then for every $\varepsilon>0$ there is $t_0>0$ such that
--   $$
--   G(x)\;\le\;\frac{\min_{y\in F}G(y)}{1-\beta(d)}+\varepsilon\qquad\text{for all } t\ge t_0 \text{ and all } x\in\mathrm{WE}(t).
--   $$
--   So at high prices, every equilibrium has total externality within the factor $1/(1-\beta(d))$ of the minimum feasible budget $B_{\min}$, up to $\varepsilon$. The factor is the classical price-of-anarchy bound for polynomials of degree $d$; for affine externalities it is $4/3$. In Example 4.3 every price $\lambda>1/2$ yields $G=8$. There, with $a$, $b$, $c$ the flows on the upper, lower and zig-zag paths, $G=(a+c)^2+(b+c)^2+\tfrac52(a+b)$, which is convex and symmetric in $(a,b)$ and minimised at $a=b=3/4$, $c=1/2$, so $B_{\min}=55/8$. The high-price ratio is therefore $64/55<4/3$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2 (p. 24) applied to the polynomial externalities of Corollary 4.3 (p. 23); Example 4.3 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities: high prices achieve `B_min/(1 − β(d))` up to `ε`** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of
Theorem 4.2, p. 24, applied to the polynomial externalities of Corollary 4.3, p. 23). Let `τ` have a
convex potential `Φ`, and let the single externality be separable and polynomial in the edge loads
`ℓ_e(x) = ∑_{(i,p)} δ_{e,(i,p)} x_{i,p}` (`δ ≥ 0`), with degrees `K ⊆ [0, d]`, `d ≥ 0`, and
coefficients `a_{κ,e} ≥ 0`. Then for every `ε > 0` there is `t₀ > 0` such that every `x ∈ WE(t)` with
`t ≥ t₀` satisfies `G(x) ≤ G(y)/(1 − β(d)) + ε` for all feasible `y`. -/
theorem corollary_4_3_polynomial_high_price (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
          ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t),
        ∀ y ∈ N.feasible,
          Inst.totalExt (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤
          Inst.totalExt (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y / (1 - betaFn d) + ε := by sorry

end CarbonPricingTraffic
