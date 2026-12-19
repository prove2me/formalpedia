-- Prove2me | Theorems.hex_80.hex_64.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_ergodic
-- name    : CarbonPricingTraffic.section_7_price_corridor_trial_and_error_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:04:14.396704+00:00
-- url     : https://prove2.me/theorems/80649d60-f859-56cd-ad2d-18fea2ed43b1
-- title:
--   Ergodic rate for trial-and-error pricing with a price corridor
-- statement:
--   This result gives an explicit $O(1/n)$ rate for the time-averaged traffic flow produced by trial-and-error pricing in a credit market with price floors and ceilings.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Start from any $\lambda^0\ge0$ and run the clamped trial-and-error update with step $\alpha>0$:
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Assume $\alpha C\le2\mu$ and put $c=\alpha(2\mu-\alpha C)\ge0$. For $n\ge1$, let $\bar x^n=\frac1n\sum_{k<n}x(\lambda^k)$ be the averaged flow. Then
--   $$n\,c\,\|\bar x^n-x^*\|^2\ \le\ \|\lambda^0-\lambda^*\|^2,$$
--   and for every pollutant $j$,
--   $$n\,c\,\bigl(G_j(\bar x^n)-G_j(x^*)\bigr)^2\ \le\ \|g_j\|^2\,\|\lambda^0-\lambda^*\|^2 .$$
--
--   When $\alpha C<2\mu$, both the averaged flow and its emissions therefore approach the corridor equilibrium at rate $O(n^{-1/2})$ in norm, with constants that depend only on the initial price error.
--
--   **Formalization Note.** The averaged flow is the pointwise average $\bar x^n_{ip}=\frac1n\sum_{k<n}x(\lambda^k)_{ip}$. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Clamped (price-corridor) trial-and-error pricing: the time-averaged flow converges to the corridor-equilibrium flow at the ergodic rate `n c ‖x̄ₙ − x*‖² ≤ ‖λ₀ − λ*‖²`, and likewise every emission level. -/
theorem section_7_price_corridor_trial_and_error_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (n : ℕ) (hn : 0 < n) :
    let c := α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2)
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 ∧
    ∀ j, (n : ℝ) * c *
      (Inst.totalExt (Inst.constExt g) j xbar - Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
