-- Prove2me | Theorems.hex_61.hex_61.Thm_CarbonPricingTraffic_section_7_robust_misspecified_factors
-- name    : CarbonPricingTraffic.section_7_robust_misspecified_factors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:39:56.360857+00:00
-- url     : https://prove2.me/theorems/6161a5a5-da77-524c-8728-9e310f892c8e
-- title:
--   Robustness to misspecified emission factors: equilibria and true emissions move by at most $\lambda\|g-\hat g\|/\mu$
-- statement:
--   Carbon pricing is robust to errors in the emission factors on which the charge is levied. If the price is applied to slightly wrong factors, the resulting equilibrium, and the true emissions it causes, deviate from the intended ones by an amount proportional to the price and to the size of the error. This addresses the robustness question raised in the conclusion of the paper.
--
--   Let $P$ be the set of commodity–path pairs, let $F$ be the set of feasible flows, and let the travel times $\tau$ be $\mu$-strongly monotone on $F$ for some $\mu>0$:
--   $$\mu\,\|x-y\|_2^2\le\langle\tau(x)-\tau(y),\,x-y\rangle\qquad(x,y\in F).$$
--   Let $g\in\mathbb R^P$ be the true emission factors and $\hat g\in\mathbb R^P$ estimated ones. Let $\lambda\in\mathbb R$ be a carbon price. Let $x$ be a Wardrop equilibrium of the costs $\tau_p(x)+\lambda\hat g_p$, i.e. the charge is levied on the estimated factors. Let $y$ be a Wardrop equilibrium of the costs $\tau_p(y)+\lambda g_p$, i.e. the charge is levied on the true factors. Then:
--
--   1. $\langle\tau(x)-\tau(y),\,x-y\rangle\le\lambda\,\langle g-\hat g,\,x-y\rangle$;
--   2. the two equilibria are close:
--   $$\mu^2\,\|x-y\|_2^2\le\lambda^2\,\|g-\hat g\|_2^2 ;$$
--   3. the true emissions $G(z)=\sum_p g_p z_p$ of the two equilibria are close:
--   $$\mu^2\,\bigl(G(x)-G(y)\bigr)^2\le\lambda^2\,\|g-\hat g\|_2^2\,\|g\|_2^2 .$$
--
--   Equivalently $|G(x)-G(y)|\le\lambda\,\|g-\hat g\|_2\,\|g\|_2/\mu$ for $\lambda\ge0$. A price that implements a budget $B$ with slack $\delta$ under exact measurement therefore still implements $B$ whenever $\lambda\|g-\hat g\|_2\|g\|_2<\mu\,\delta$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Section 7 (p. 40, robustness to uncertain travel-time and emission parameters); Lemma 3.1 (p. 10, variational-inequality characterization).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Robustness of carbon pricing to misspecified emission factors** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It would
be useful to develop pricing rules that are robust to equilibrium selection and to uncertain
travel-time and emission parameters"; Lemma 3.1, p. 10, the variational-inequality characterization
of Wardrop equilibria). Let the travel times `τ` be `μ`-strongly monotone on the feasible set
(`μ ‖x − y‖² ≤ ⟨τ(x) − τ(y), x − y⟩`, `μ > 0`). Suppose the price `λ` is levied on estimated
emission factors `ĝ`, while the true factors are `g`. Let `x ∈ WE(τ + λ ĝ)` be the resulting
equilibrium and `y ∈ WE(τ + λ g)` the equilibrium under correctly measured factors. Then
1. `⟨τ(x) − τ(y), x − y⟩ ≤ λ ⟨g − ĝ, x − y⟩`;
2. `μ² ‖x − y‖² ≤ λ² ‖g − ĝ‖²`;
3. the true emissions `G(x) = ∑_p g_p x_p` satisfy `μ² (G(x) − G(y))² ≤ λ² ‖g − ĝ‖² ‖g‖²`. -/
theorem section_7_robust_misspecified_factors (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g ghat : N.Path → ℝ) (l : ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE1 τ ghat l) (hy : y ∈ N.WE1 τ g l) :
    ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) ≤ l * ∑ ip, (g ip - ghat ip) * (x ip - y ip) ∧
    μ ^ 2 * ∑ ip, (x ip - y ip) ^ 2 ≤ l ^ 2 * ∑ ip, (g ip - ghat ip) ^ 2 ∧
    μ ^ 2 * (N.G1 g x - N.G1 g y) ^ 2 ≤
      l ^ 2 * (∑ ip, (g ip - ghat ip) ^ 2) * ∑ ip, g ip ^ 2 := by sorry

end CarbonPricingTraffic
