-- Prove2me | Theorems.hex_a0.hex_04.Thm_CarbonPricingTraffic_section_7_robust_misspecified_model
-- name    : CarbonPricingTraffic.section_7_robust_misspecified_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:42:39.415539+00:00
-- url     : https://prove2.me/theorems/a0044bc4-3531-54ef-9c0c-885b29e949d3
-- title:
--   Robustness to misspecified travel times and emission factors: $\mu\|x-y\|\le\|\hat\tau(x)-\tau(x)+\lambda(\hat g-g)\|$
-- statement:
--   The equilibrium induced by a carbon price is stable under errors in both the travel-time model and the emission factors. The deviation from the true equilibrium, and from its true emissions, is bounded by the size of the model error at the realized flow, divided by the strong-monotonicity constant. This addresses the robustness question raised in the conclusion of the paper.
--
--   Let $P$ be the set of commodity–path pairs, $F$ the set of feasible flows, and let the true travel times $\tau$ be $\mu$-strongly monotone on $F$ for some $\mu>0$:
--   $$\mu\,\|x-y\|_2^2\le\langle\tau(x)-\tau(y),\,x-y\rangle\qquad(x,y\in F).$$
--   Let $g$ be the true emission factors. Let $\hat\tau$ and $\hat g$ be a misspecified travel-time model and misspecified factors; no assumption is made on $\hat\tau$. Fix a price $\lambda$. Let $x$ be a Wardrop equilibrium of the misspecified costs $\hat\tau_p(x)+\lambda\hat g_p$, and let $y$ be a Wardrop equilibrium of the true costs $\tau_p(y)+\lambda g_p$. Define the model error at $x$:
--   $$e_p=\hat\tau_p(x)-\tau_p(x)+\lambda(\hat g_p-g_p).$$
--   Then:
--
--   1. $\mu^2\,\|x-y\|_2^2\le\|e\|_2^2$;
--   2. the true emissions $G(z)=\sum_p g_p z_p$ satisfy
--   $$\mu^2\,\bigl(G(x)-G(y)\bigr)^2\le\|e\|_2^2\,\|g\|_2^2 .$$
--
--   So $\|x-y\|_2\le\|e\|_2/\mu$ and $|G(x)-G(y)|\le\|e\|_2\|g\|_2/\mu$. A uniform travel-time error $|\hat\tau_p-\tau_p|\le\varepsilon$ together with a factor error $\|\hat g-g\|_2\le\eta$ moves the true emissions by at most $(\varepsilon\sqrt{|P|}+|\lambda|\eta)\|g\|_2/\mu$. If $\hat\tau=\tau$, this reduces to the bound for misspecified emission factors alone.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Section 7 (p. 40, robustness to uncertain travel-time and emission parameters); Lemma 3.1 (p. 10, variational-inequality characterization).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Robustness of carbon pricing to misspecified travel times and emission factors**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: "It would be useful to develop pricing rules that are robust to equilibrium
selection and to uncertain travel-time and emission parameters"; Lemma 3.1, p. 10, the
variational-inequality characterization of Wardrop equilibria). Let the true travel times `τ` be
`μ`-strongly monotone on the feasible set (`μ ‖x − y‖² ≤ ⟨τ(x) − τ(y), x − y⟩`, `μ > 0`), and let
`g` be the true emission factors. Let `x` be an equilibrium of a misspecified model, with travel
times `τ̂` and estimated factors `ĝ` (`x ∈ WE(τ̂ + λ ĝ)`), and `y ∈ WE(τ + λ g)` the equilibrium of
the true model at the same price `λ`. With the model error at `x`,
`e_p = τ̂_p(x) − τ_p(x) + λ (ĝ_p − g_p)`,
1. `μ² ‖x − y‖² ≤ ‖e‖²`;
2. the true emissions `G(x) = ∑_p g_p x_p` satisfy `μ² (G(x) − G(y))² ≤ ‖e‖² ‖g‖²`. -/
theorem section_7_robust_misspecified_model (N : Inst) (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g ghat : N.Path → ℝ) (l : ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE1 τhat ghat l) (hy : y ∈ N.WE1 τ g l) :
    let e : N.Path → ℝ := fun ip => τhat x ip - τ x ip + l * (ghat ip - g ip)
    μ ^ 2 * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, e ip ^ 2 ∧
    μ ^ 2 * (N.G1 g x - N.G1 g y) ^ 2 ≤ (∑ ip, e ip ^ 2) * ∑ ip, g ip ^ 2 := by sorry

end CarbonPricingTraffic
