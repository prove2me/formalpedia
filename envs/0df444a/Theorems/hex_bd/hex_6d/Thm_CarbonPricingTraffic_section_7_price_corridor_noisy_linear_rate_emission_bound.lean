-- Prove2me | Theorems.hex_bd.hex_6d.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_linear_rate_emission_bound
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_linear_rate_emission_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:09:24.481607+00:00
-- url     : https://prove2.me/theorems/bd6db69a-375c-5451-a136-4ff3575051a4
-- title:
--   Noisy corridor pricing: geometric two-sided bound on the emission error
-- statement:
--   **Noisy trial-and-error pricing inside a price corridor (Section 7): geometric two-sided bound on the emission error.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Each pollutant has a price corridor $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Let $(\lambda^*,x^*)$ be a corridor equilibrium: $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$, $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$, $\lambda^*_j>\underline\lambda_j\Rightarrow G_j(x^*)\ge B_j$, and $\lambda^*_j<\overline\lambda_j\Rightarrow G_j(x^*)\le B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   Starting from $\lambda^0\ge0$, the regulator observes noisy emissions $o^k$ and updates
--   $$\lambda^{k+1}_j=\min\bigl\{\overline\lambda_j,\ \max\{\underline\lambda_j,\ \lambda^k_j+\alpha(o^k_j-B_j)\}\bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ with $\kappa>0$;
--   2. $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$;
--   3. $\|o^k-G(x(\lambda^k))\|\le V$ for all $k$.
--
--   Then, with $q=\sqrt{1-\alpha\kappa}\in[0,1)$, for every round $n$ and every pollutant $j$,
--   $$\mu\,\bigl|G_j(x(\lambda^n))-G_j(x^*)\bigr|\le\|g_j\|\sqrt C\,\Bigl(q^n\|\lambda^0-\lambda^*\|+\frac{\alpha V}{1-q}\Bigr).$$
--
--   Under a corridor the equilibrium emissions $G_j(x^*)$ may lie above the cap (when the ceiling binds) or below it (when the floor binds), so the natural target is $G_j(x^*)$ itself rather than $B_j$. Emissions along the noisy price path approach this target geometrically, in both directions, up to a residual proportional to the noise level $V$.
--
--   **Formalization Note** Assumption 1 is stated as $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$ for all $\lambda\ge0$. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Emission-error bound for noisy corridor pricing: under the hypotheses of the noisy corridor linear rate with `κ > 0`, `μ |G_j(x(λ_n)) − G_j(x*)| ≤ ‖g_j‖ √C (q^n ‖λ_0 − λ*‖ + α V / (1 − q))` with `q = √(1 − α κ)` and `C = Σ_j ‖g_j‖²` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_linear_rate_emission_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n j, μ * |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
        Inst.totalExt (Inst.constExt g) j xstar| ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
          α * V / (1 - Real.sqrt (1 - α * κ))) := by sorry

end CarbonPricingTraffic
