-- Prove2me | Theorems.hex_4a.hex_a9.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_budget_deviation_bound
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_budget_deviation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:10:50.880516+00:00
-- url     : https://prove2.me/theorems/4aa9cb94-30a3-50ee-953e-6cb5c7541f98
-- title:
--   Noisy weighted corridor pricing: geometric bounds on budget overshoot and undershoot
-- statement:
--   **Noisy corridor pricing with a separate step weight for each credit market: two-sided geometric bounds on deviations from the emission budgets.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   The regulator observes noisy emissions $o^k$ and runs the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\bigr\}\Bigr\},\qquad\alpha>0,\ \lambda^0\ge0,$$
--   under these assumptions:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm, with $\kappa>0$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the weighted observation errors are bounded: $\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^k)))^2\bigr)^{1/2}\le V$ for all $k$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $R_n=q^n\|\lambda^0-\lambda^*\|_w+\alpha V/(1-q)$. Then for every round $n$:
--
--   1. for each pollutant $j$ whose equilibrium price is below the ceiling ($\lambda^*_j<h_j$),
--   $$\mu\bigl(G_j(x(\lambda^n))-B_j\bigr)\le\|g_j\|\sqrt{C_w}\,R_n;$$
--   2. for each pollutant $j$ whose equilibrium price is above the floor ($\lambda^*_j>\ell_j$),
--   $$\mu\bigl(B_j-G_j(x(\lambda^n))\bigr)\le\|g_j\|\sqrt{C_w}\,R_n .$$
--
--   Overshooting the budget is thus controlled whenever the ceiling is not binding, and undershooting whenever the floor is not binding. Both deviations decay geometrically, up to a residual proportional to the weighted noise level. With $w\equiv1$ these are the budget-deviation bounds for the unweighted noisy corridor update.
--
--   **Formalization Note** Assumption 1 is stated as $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$ for all $\lambda\ge0$. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Budget-deviation bounds for noisy weighted corridor pricing: under the hypotheses of the weighted noisy corridor linear rate with `κ > 0` (step `α w_j` clamped to `[lo j, hi j]`, weighted errors `√(Σ_j w_j (obs_kj − G_j)²) ≤ V`), overshoot `μ (G_j(x(λ_n)) − B_j)` (when `λ*_j < h_j`) and undershoot `μ (B_j − G_j(x(λ_n)))` (when `ℓ_j < λ*_j`) are both at most `‖g_j‖ √C_w (q^n ‖λ_0 − λ*‖_w + α V / (1 − q))`, `q = √(1 − α κ)` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_separate_steps_budget_deviation_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    (∀ n j, ls j < hi j → μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ)))) ∧
    (∀ n j, lo j < ls j → μ * (B j - Inst.totalExt (Inst.constExt g) j (xs (lam n))) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ)))) := by sorry

end CarbonPricingTraffic
