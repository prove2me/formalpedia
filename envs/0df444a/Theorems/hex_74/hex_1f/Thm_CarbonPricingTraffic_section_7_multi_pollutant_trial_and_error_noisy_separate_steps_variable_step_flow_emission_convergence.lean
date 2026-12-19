-- Prove2me | Theorems.hex_74.hex_1f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_step_flow_emission_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_step_flow_emission_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:39:26.024756+00:00
-- url     : https://prove2.me/theorems/741f8588-f82a-5789-9d35-9b0efb927941
-- title:
--   Noisy pricing with non-summable steps and vanishing errors: flows, emissions and observations converge; caps met up to any ε
-- statement:
--   **Noisy trial-and-error pricing with non-summable steps and vanishing measurement errors: the flows, the true emissions and the observed emissions converge, and the caps are met up to any tolerance.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator observes emissions with an error and uses a step-size schedule $(\eta_k)$. In period $k$ it observes $o_{k,j}$ instead of $G_j(x(\lambda^k))$, and starting from $\lambda^0\ge0$ it sets
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j\bigl(o_{k,j}-B_j\bigr)\bigr\}.$$
--   The size of the period-$k$ error is measured in the dual weighted norm,
--   $$e_k=\Bigl(\sum_jw_j\bigl(o_{k,j}-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}.$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. for every $k$: $\eta_k>0$, $\eta_k\kappa\le1$ and $\eta_kC_w^2\le\kappa\mu^2$;
--   3. $\kappa>0$, the schedule is not summable ($\sum_{k=0}^{n-1}\eta_k\to\infty$), and the measurement errors vanish: $e_k\to0$.
--
--   Then, writing $x^k=x(\lambda^k)$:
--
--   1. $x^k\to x^*$;
--   2. $G_j(x^k)\to G_j(x^*)$ for every $j$;
--   3. the observed emissions converge to the same limit: $o_{k,j}\to G_j(x^*)$ for every $j$;
--   4. for every $\varepsilon>0$, eventually $G_j(x^k)\le B_j+\varepsilon$ for every $j$.
--
--   Thus the scheme run with improving measurements and a non-summable schedule, for instance decreasing steps, eventually meets every cap up to any prescribed tolerance, and the regulator's own observations confirm it in the limit.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Divergence of the cumulative step and vanishing of the errors are stated with `Filter.Tendsto`; "eventually" is `∀ᶠ k in Filter.atTop`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the noisy variable-step convergence result (κ > 0, Σ η_k = ∞, e_k → 0): x(λ_k) → x*, G_j(x(λ_k)) → G_j(x*), the observations o_kj → G_j(x*), and for every ε > 0 eventually G_j(x(λ_k)) ≤ B_j + ε for all j. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_step_flow_emission_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ) (hκ0 : 0 < κ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηκ : ∀ k, η k * κ ≤ 1)
    (hηC : ∀ k, η k * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + η k * w j * (obs k j - B j)))
    (hdiv : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, η k) Filter.atTop Filter.atTop)
    (hnoise : Filter.Tendsto (fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhds xstar) ∧
    (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k))) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
    (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
    ∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ j, Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε := by sorry

end CarbonPricingTraffic
