-- Prove2me | Theorems.hex_c9.hex_14.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:16:36.45691+00:00
-- url     : https://prove2.me/theorems/c914f184-f247-5bef-96f9-e3b3ef84fe2d
-- title:
--   Noisy pricing with separate step weights and variable scale: weighted noise accumulation bound
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing with a separate step weight for each credit market and a variable common step scale stays stable when emissions are measured with errors. Price errors measured in the natural weighted norm grow by at most the accumulated weighted observation errors.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Fix weights $w_j>0$ and scales $\eta_k>0$ with $\eta_k\sum_jw_j\|g_j\|^2\le2\mu$. In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$, and updates
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j\,(o^k_j-B_j)\bigr\}.$$
--   Write $\|v\|_{w}=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$, and define the weighted observation error
--   $$\nu_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}.$$
--   Then, for every $n$,
--   $$\|\lambda^n-\lambda^*\|_{w}\ \le\ \|\lambda^0-\lambda^*\|_{w}+\sum_{k<n}\eta_k\,\nu_k .$$
--
--   In particular the prices stay bounded whenever $\sum_k\eta_k\nu_k<\infty$.
--
--   **Formalization Note.** The step for pollutant $j$ in round $k$ is `η k * w j`. Norms are written as square roots of weighted sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy multi-pollutant projected pricing with steps `η_k w_j` (`η_k Σ_j w_j ‖g_j‖² ≤ 2μ`): in the weighted norm `‖v‖_w² = Σ_j v_j² / w_j`, `‖λₙ − λ*‖_w ≤ ‖λ₀ − λ*‖_w + Σ_{k<n} η_k ν_k` with `ν_k² = Σ_j w_j (o_{k,j} − G_j(x(λ_k)))²`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηC : ∀ k, η k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + η k * w j * (obs k j - B j))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
      ∑ k ∈ Finset.range n, η k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by sorry

end CarbonPricingTraffic
