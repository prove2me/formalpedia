-- Prove2me | Theorems.hex_cf.hex_06.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_linear_rate_flow_bound
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_linear_rate_flow_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:37:46.09376+00:00
-- url     : https://prove2.me/theorems/cf069972-259d-5233-b148-7c8280466ef9
-- title:
--   Noisy corridor pricing: geometric bound on the flow error
-- statement:
--   **Noisy corridor pricing: explicit geometric bound on the traffic flow error.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. Write $C=\sum_j\|g_j\|^2$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   The regulator observes noisy emissions $o^k$ and runs the clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha(o^k_j-B_j)\bigr\}\Bigr\},\qquad\alpha>0,\ \lambda^0\ge0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ with $\kappa>0$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$;
--   3. $\|o^k-G(x(\lambda^k))\|\le V$ for all $k$.
--
--   Then, with $q=\sqrt{1-\alpha\kappa}\in[0,1)$, for every $n$,
--   $$\mu\,\|x(\lambda^n)-x^*\|\le\sqrt C\,\Bigl(q^n\|\lambda^0-\lambda^*\|+\frac{\alpha V}{1-q}\Bigr).$$
--
--   The traffic pattern induced by noisy corridor prices thus approaches the corridor-equilibrium flow geometrically fast, up to a residual error proportional to the noise level.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Flow-error bound for noisy corridor pricing: under the hypotheses of the noisy corridor linear rate with `κ > 0`, `μ ‖x(λ_n) − x*‖ ≤ √C (q^n ‖λ_0 − λ*‖ + α V / (1 − q))` with `q = √(1 − α κ) < 1` and `C = Σ_j Σ_ip g_j ip²`. -/
theorem section_7_price_corridor_noisy_linear_rate_flow_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    ∀ n, μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt (∑ j, ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
          α * V / (1 - Real.sqrt (1 - α * κ))) := by sorry

end CarbonPricingTraffic
