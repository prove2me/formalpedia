-- Prove2me | Theorems.hex_c2.hex_be.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:00:37.685021+00:00
-- url     : https://prove2.me/theorems/c2be8a30-4849-5cf5-8a5f-c873f677426d
-- title:
--   Separate per-pollutant step weights with a variable common step scale
-- statement:
--   This result combines two features of multi-pollutant trial-and-error pricing: a separate step weight for each credit market, and a common step scale that may vary from round to round. A regulator can thus adjust each pollutant's price at its own speed while gradually reducing the overall step size.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Fix weights $w_j>0$, one per pollutant, and scales $\eta_k>0$ with
--   $$\eta_k\sum_jw_j\|g_j\|^2\le\mu\quad\text{for all }k .$$
--   Start from any $\lambda^0\ge0$ and update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\eta_kw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Measure price errors in the weighted norm
--   $$D_k=\sum_j\frac{(\lambda^k_j-\lambda^*_j)^2}{w_j}.$$
--   Then:
--
--   1. $D_{k+1}\le D_k-\eta_k\,\mu\,\|x(\lambda^k)-x^*\|^2$ for every $k$;
--   2. $\mu\sum_{k<n}\eta_k\,\|x(\lambda^k)-x^*\|^2\le D_0$ for every $n$.
--
--   In particular, if $\sum_k\eta_k=\infty$, the flow error becomes arbitrarily small along a subsequence.
--
--   **Formalization Note.** The step for pollutant $j$ in round $k$ is the product `η k * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant projected pricing with steps `η_k w_j` (per-pollutant weights `w_j`, common variable scale `η_k`, `η_k Σ_j w_j ‖g_j‖² ≤ μ`): the weighted distance `Σ_j (λ_{k,j} − λ*_j)² / w_j` decreases by `η_k μ ‖x(λ_k) − x*‖²` per round, so `μ Σ_{k<n} η_k ‖x(λ_k) − x*‖² ≤ Σ_j (λ_{0,j} − λ*_j)² / w_j`. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηC : ∀ k, η k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j ≤ ∑ j, (lam k j - ls j) ^ 2 / w j -
      η k * μ * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∀ n, μ * ∑ k ∈ Finset.range n, η k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
