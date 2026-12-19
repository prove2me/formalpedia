-- Prove2me | Theorems.hex_92.hex_b8.Thm_CarbonPricingTraffic_section_7_price_corridor_revenue_linear_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_revenue_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:41:06.068485+00:00
-- url     : https://prove2.me/theorems/92b8cdc9-98e1-53e0-918f-b0471d768bf7
-- title:
--   Revenue converges geometrically under weighted price-corridor pricing
-- statement:
--   **Revenue converges geometrically under weighted price-corridor pricing.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ on the feasible flows ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$ and caps $B_j$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $0\le\ell_j$. Let $x(\lambda)$ be a Wardrop equilibrium at nonnegative prices $\lambda$, and let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Fix weights $w_j>0$, a step size $\alpha>0$ and $\kappa$ such that the emission response is $\kappa$-strong in the weighted norm,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\sum_j(\lambda_j-\lambda^*_j)^2/w_j\quad\text{for all }\lambda\ge0,$$
--   and $\alpha\kappa\le1$, $\alpha C_w^2\le\kappa\mu^2$ with $C_w=\sum_jw_j\|g_j\|^2$. Run the corridor update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}$$
--   from $\lambda^0\ge0$. Write $D_0=\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j$, $q=1-\alpha\kappa$ and $L_j=\|g_j\|\sqrt{C_w}/\mu$. Then for every $n$ the revenue $R_n=\sum_j\lambda^n_jG_j(x(\lambda^n))$ satisfies
--   $$|R_n-R^*|\le\Bigl(\sum_j\sqrt{w_j}\,|G_j(x^*)|+|\lambda^*_j|L_j\Bigr)\sqrt{q^nD_0}+\Bigl(\sum_j\sqrt{w_j}\,L_j\Bigr)q^nD_0,$$
--   where $R^*=\sum_j\lambda^*_jG_j(x^*)$.
--
--   The revenue of a hybrid cap-and-corridor scheme therefore converges geometrically to its equilibrium value, with explicit constants.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`, and the hypotheses are exactly those of the weighted price-corridor linear-rate theorem.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted price-corridor linear-rate theorem, with q = 1 − α κ and D_0 = Σ_j (λ⁰_j − λ*_j)²/w_j, the revenue R_n = Σ_j λⁿ_j G_j(x(λⁿ)) satisfies |R_n − R*| ≤ A √(qⁿ D_0) + C qⁿ D_0 with A = Σ_j (√w_j |G_j(x*)| + |λ*_j| L_j), C = Σ_j √w_j L_j, L_j = ‖g_j‖ √C_w / μ. -/
theorem section_7_price_corridor_revenue_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, |∑ j, lam n j * Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
        ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar| ≤
      (∑ j, (Real.sqrt (w j) * |Inst.totalExt (Inst.constExt g) j xstar| +
          |ls j| * (Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ))) *
          Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        (∑ j, Real.sqrt (w j) *
          (Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ)) *
          ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
