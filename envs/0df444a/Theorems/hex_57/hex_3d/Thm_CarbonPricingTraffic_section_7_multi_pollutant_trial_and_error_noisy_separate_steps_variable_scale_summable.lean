-- Prove2me | Theorems.hex_57.hex_3d.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale_summable
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale_summable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:14:03.552507+00:00
-- url     : https://prove2.me/theorems/573d201c-c461-5b2a-bad3-f77664655487
-- title:
--   Noisy pricing with separate step weights and variable scale: summability of the step-weighted flow error
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing with a separate step weight for each credit market and a variable common step scale still makes the step-weighted squared flow error summable when emissions are measured with errors, provided the step-weighted observation errors are summable.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Fix weights $w_j>0$ and scales $\eta_k>0$ with $\eta_k\sum_jw_j\|g_j\|^2\le\mu$. In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$, and updates from any $\lambda^0\ge0$
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j\,(o^k_j-B_j)\bigr\}.$$
--   Write $\|v\|_{w}=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$, and define the weighted observation error
--   $$\nu_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}.$$
--   Assume that $\sum_{k<n}\eta_k\nu_k\le S$ for every $n$. Then, for every $n$,
--   $$\mu\sum_{k<n}\eta_k\,\|x(\lambda^k)-x^*\|^2\ \le\ \bigl(\|\lambda^0-\lambda^*\|_{w}+S\bigr)^2+2S^2 .$$
--
--   So $\sum_k\eta_k\|x(\lambda^k)-x^*\|^2<\infty$, and if $\sum_k\eta_k=\infty$ the flow error becomes arbitrarily small along a subsequence. With $w\equiv1$ this is the noisy variable-step summability estimate, and with exact measurements ($S=0$) it is the weighted variable-scale estimate with bound $\|\lambda^0-\lambda^*\|_w^2$.
--
--   **Formalization Note.** The step for pollutant $j$ in round $k$ is `α k * w j`. Norms are written as square roots of weighted sums of squares, and $\|x\|$ for flows is Euclidean. Emissions are `Inst.totalExt (Inst.constExt g) j`. The observations are an arbitrary sequence `obs`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with step weights `w_j > 0`, a variable scale `α_k > 0` with `α_k ∑_j w_j ‖g_j‖² ≤ μ`, and noisy observations `obs`: if `∑_{k<n} α_k ν_k ≤ S` for all `n`, where `ν_k = (∑_j w_j (obs_kj − G_j(x(λᵏ)))²)^{1/2}`, then `μ ∑_{k<n} α_k ‖x(λᵏ) − x*‖² ≤ (‖λ⁰ − λ*‖_w + S)² + 2 S²` with `‖v‖_w² = ∑_j v_j² / w_j` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale_summable (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * w j * (obs k j - B j)))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n, μ * ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) ^ 2 + 2 * S ^ 2 := by sorry

end CarbonPricingTraffic
