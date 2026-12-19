-- Prove2me | Theorems.hex_aa.hex_8f.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step_price_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_variable_step_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:55:18.683538+00:00
-- url     : https://prove2.me/theorems/aa8fe2dc-f6e5-5da2-973b-207988d179a2
-- title:
--   Noisy variable-step corridor pricing: convergence of the prices
-- statement:
--   This result shows that trial-and-error pricing inside a price corridor still converges to corridor-equilibrium prices when emissions are measured with errors and the step sizes vary. The errors must be bounded, and their step-weighted sum must be finite. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   In round $k$ the regulator observes $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$. Write $\nu_k=\|o^k-G(x(\lambda^k))\|$. Start from $\lambda^0\ge0$, choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$, and update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha_k(o^k_j-B_j)\bigr\}\Bigr\}.$$
--   Assume that:
--
--   1. the errors are bounded, $\nu_k\le V$ for all $k$;
--   2. the step-weighted errors have bounded partial sums, $\sum_{k<n}\alpha_k\nu_k\le S$ for all $n$;
--   3. the steps are not summable, $\sum_k\alpha_k=\infty$.
--
--   Then there is a price vector $\bar\lambda$ with
--   $$\lambda^k\longrightarrow\bar\lambda\qquad(k\to\infty),$$
--   and $(\bar\lambda,x^*)$ is again a corridor equilibrium: $\ell_j\le\bar\lambda_j\le h_j$, $x^*\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $\bar\lambda_j>\ell_j\Rightarrow G_j(x^*)\ge B_j$, and $\bar\lambda_j<h_j\Rightarrow G_j(x^*)\le B_j$.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. Non-summability is `¬ Summable α`, and convergence of prices is in the product topology on $\mathbb R^J$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy corridor-clamped pricing with variable steps `α_k C ≤ μ`, `Σ α_k = ∞`, bounded errors `ν_k ≤ V` and `Σ_{k<n} α_k ν_k ≤ S`: the prices `λ_k` converge to a corridor-equilibrium price vector `λ̄` for the flow `x*`. -/
theorem section_7_price_corridor_noisy_variable_step_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by sorry

end CarbonPricingTraffic
