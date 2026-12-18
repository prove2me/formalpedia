-- Prove2me | Theorems.hex_ba.hex_62.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_implementability
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_implementability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:13:37.347623+00:00
-- url     : https://prove2.me/theorems/ba62dfae-f3d7-591a-b001-a3de3738daf3
-- title:
--   Polynomial edge externalities: $B/(1-\beta(d))$ is implementable for strictly feasible $B$
-- statement:
--   Consider a traffic network with continuous travel times $\tau$ on the set $F$ of feasible flows and a single externality class that is separable and polynomial in the edge loads $\ell_e(x)=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$ ($\delta\ge0$):
--   $$
--   g_{i,p}(x)=\sum_{\kappa\in K}\sum_e\delta_{e,(i,p)}\,a_{\kappa,e}\,\ell_e(x)^{\kappa},
--   $$
--   with a finite set of degrees $K\subseteq[0,d]$, $d\ge0$, and coefficients $a_{\kappa,e}\ge0$. Let $\beta(0)=0$ and $\beta(d)=d/(d+1)^{(d+1)/d}$ for $d>0$.
--
--   Then for every strictly feasible budget $B$ (some feasible flow has $G<B$), the relaxed budget
--   $$
--   \frac{B}{1-\beta(d)}
--   $$
--   is implementable: there are a price $\lambda\ge0$ and a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ with $G(x)\le B/(1-\beta(d))$.
--
--   This is Corollary 4.3, statement 1, for one externality class given explicitly as a polynomial in the edge loads. The relaxation factor $1/(1-\beta(d))$ is the classical price-of-anarchy bound for polynomial latencies of degree $d$; it equals $4/3$ for affine externalities and grows like $d/\log d$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3 statement 1 (p. 23) via Theorem 3.4 (p. 15), for a single externality class polynomial in the edge loads

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities: relaxation factor `1/(1 - β(d))` suffices for implementability**
(Corollary 4.3, statement 1, of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, p. 23, for a single externality class that is separable and polynomial
in the edge loads, via Theorem 3.4, p. 15). Let `τ` be continuous on `F`, let
`ℓ_e(x) = ∑ δ_{e,(i,p)} x_{i,p}` with `δ ≥ 0`, let `K ⊆ [0, d]` be finite, `d ≥ 0`, `a_{κ,e} ≥ 0`, and
`g_{i,p}(x) = ∑_{κ ∈ K} ∑_e δ_{e,(i,p)} a_{κ,e} ℓ_e(x)^κ`. Then for every strictly feasible budget `B`,
the relaxed budget `B / (1 - β(d))` is implementable. -/
theorem corollary_4_3_polynomial_implementability (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) (B : ℝ)
    (hB : N.StrictlyFeasible (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B)) :
    N.BudgetImplementable τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => B / (1 - betaFn d)) := by sorry

end CarbonPricingTraffic
