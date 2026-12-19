-- Prove2me | Theorems.hex_b5.hex_cc.Thm_CarbonPricingTraffic_section_7_price_corridor_social_cost_linear_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_social_cost_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:19:49.62829+00:00
-- url     : https://prove2.me/theorems/b5cc5d6a-322c-53e5-a4c1-781003e923cf
-- title:
--   Carbon-inclusive social cost converges geometrically under weighted price-corridor pricing
-- statement:
--   **Carbon-inclusive social cost converges geometrically under weighted price-corridor pricing.**
--
--   Consider a traffic network with $J$ pollutants with constant emission factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$, caps $B_j$ and arbitrary social costs $\sigma_j\in\mathbb R$. The latency map $\tau$ is, on the feasible flows, $\mu$-strongly monotone ($\mu>0$) and $L_\tau$-Lipschitz ($L_\tau\ge0$). Each pollutant has a price corridor $[\ell_j,h_j]$ with $0\le\ell_j$. Let $x(\lambda)$ be a Wardrop equilibrium at nonnegative prices $\lambda$, and let $(\lambda^*,x^*)$ be a corridor equilibrium: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Fix weights $w_j>0$, a step size $\alpha>0$ and $\kappa$ such that:
--
--   1. the emission response is $\kappa$-strong in the weighted norm, i.e. $\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\sum_j(\lambda_j-\lambda^*_j)^2/w_j$ for all $\lambda\ge0$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$, where $C_w=\sum_jw_j\|g_j\|^2$.
--
--   Run the weighted corridor update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}$$
--   from $\lambda^0\ge0$. Write $D_0=\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j$, $q=1-\alpha\kappa$ and $K=\sqrt{C_w}/\mu$. Then for every $n$ the carbon-inclusive social cost $S(x)=\langle\tau(x),x\rangle+\sum_j\sigma_jG_j(x)$ satisfies
--   $$\bigl|S(x(\lambda^n))-S(x^*)\bigr|\le\Bigl(L_\tau\|x^*\|+\|\tau(x^*)\|+\sum_j|\sigma_j|\,\|g_j\|\Bigr)K\sqrt{q^nD_0}+L_\tau K^2\,q^nD_0 .$$
--
--   The social cost of the traffic pattern therefore converges to its equilibrium value at the geometric rate $q^{n/2}$, with explicit constants.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The hypotheses are those of the weighted price-corridor linear-rate theorem plus Lipschitz continuity of $\tau$ on the feasible flows.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted price-corridor linear-rate theorem and L_τ-Lipschitz τ, with q = 1 − α κ, D_0 = Σ_j (λ⁰_j − λ*_j)²/w_j and K = √C_w / μ: the social cost S(x) = ⟨τ(x),x⟩ + Σ_j σ_j G_j(x) satisfies |S(x(λⁿ)) − S(x*)| ≤ (L_τ ‖x*‖ + ‖τ(x*)‖ + Σ_j |σ_j| ‖g_j‖) K √(qⁿ D_0) + L_τ K² qⁿ D_0. -/
theorem section_7_price_corridor_social_cost_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 ≤ Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (σ : J → ℝ)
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
    ∀ n, |(∑ ip, τ (xs (lam n)) ip * xs (lam n) ip +
          ∑ j, σ j * Inst.totalExt (Inst.constExt g) j (xs (lam n))) -
        (∑ ip, τ xstar ip * xstar ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g) j xstar)| ≤
      (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2) +
          ∑ j, |σ j| * Real.sqrt (∑ ip, g j ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) *
          Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ^ 2 *
          ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
