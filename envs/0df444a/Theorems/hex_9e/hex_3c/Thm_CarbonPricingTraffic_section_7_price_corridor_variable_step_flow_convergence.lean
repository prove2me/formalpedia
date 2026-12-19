-- Prove2me | Theorems.hex_9e.hex_3c.Thm_CarbonPricingTraffic_section_7_price_corridor_variable_step_flow_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_variable_step_flow_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:57:59.031719+00:00
-- url     : https://prove2.me/theorems/9e3cd837-2740-553c-a966-5c9ab837dd87
-- title:
--   Variable-step corridor pricing: the flows converge
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing with price floors and ceilings and variable step sizes drives the traffic flow to the corridor-equilibrium flow. The traffic converges along the whole sequence, not only along a subsequence.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Start from any $\lambda^0\ge0$ and choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$ and $\sum_k\alpha_k=\infty$. Run the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_k\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Then
--   $$\|x(\lambda^k)-x^*\|^2\ \longrightarrow\ 0 .$$
--
--   The step sizes need not tend to zero; they only need to be uniformly small ($\alpha_kC\le\mu$) and not summable. This strengthens the [corridor variable-step result](p2m:theorem/10690495-ca8f-50bc-90ea-74cf5b0bf73d), which gave only $\liminf_k\|x(\lambda^k)-x^*\|=0$.
--
--   **Formalization Note.** Divergence of $\sum_k\alpha_k$ is `¬ Summable α`. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Clamped (price-corridor) trial-and-error pricing with variable steps `α_k > 0`, `α_k C ≤ μ`, `Σ α_k = ∞`: the equilibrium flows converge to the corridor-equilibrium flow, `‖x(λ_k) − x*‖² → 0`. -/
theorem section_7_price_corridor_variable_step_flow_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (hdiv : ¬ Summable α) :
    Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
