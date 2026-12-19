-- Prove2me | Theorems.hex_b9.hex_ca.Thm_CarbonPricingTraffic_section_7_price_corridor_residual_monotone
-- name    : CarbonPricingTraffic.section_7_price_corridor_residual_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:31.402489+00:00
-- url     : https://prove2.me/theorems/b9ca95fd-67a2-53bd-9fcb-1f840e9be039
-- title:
--   Corridor pricing: price changes are nonincreasing for $\alpha C \le 2\mu$
-- statement:
--   This result shows that trial-and-error pricing inside a price corridor is a nonexpansive map whenever the step is at most $2\mu/C$. As a consequence, the size of the successive price changes never increases.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $0\le\ell_j\le h_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$.
--
--   Run the clamped update with a constant step $\alpha>0$ from any $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   If $\alpha C\le2\mu$, then for every $k$,
--   $$\|\lambda^{k+2}-\lambda^{k+1}\|^2\ \le\ \|\lambda^{k+1}-\lambda^k\|^2 .$$
--
--   No corridor equilibrium and no strong response condition is assumed. The price changes $\|\lambda^{k+1}-\lambda^k\|$ are $\alpha$ times the clamped excess emissions, so the regulator's observed imbalance $\|\lambda^{k+1}-\lambda^k\|/\alpha$ is a monotone stopping signal. The range $\alpha C\le2\mu$ is the classical range in which a projected gradient step with a co-coercive operator is nonexpansive.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For `α C ≤ 2μ`, the corridor-clamped trial-and-error update is nonexpansive, so `‖λ^{k+2} - λ^{k+1}‖² ≤ ‖λ^{k+1} - λ^k‖²` for all `k`. -/
theorem section_7_price_corridor_residual_monotone (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ k, ∑ j, (lam (k + 2) j - lam (k + 1) j) ^ 2 ≤ ∑ j, (lam (k + 1) j - lam k j) ^ 2 := by sorry

end CarbonPricingTraffic
