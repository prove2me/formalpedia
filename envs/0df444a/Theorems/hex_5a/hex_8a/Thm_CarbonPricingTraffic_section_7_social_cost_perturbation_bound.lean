-- Prove2me | Theorems.hex_5a.hex_8a.Thm_CarbonPricingTraffic_section_7_social_cost_perturbation_bound
-- name    : CarbonPricingTraffic.section_7_social_cost_perturbation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:13:42.158993+00:00
-- url     : https://prove2.me/theorems/5a8a416e-3056-5f10-a0c5-683dc35cd25c
-- title:
--   Social-cost perturbation bound: |S(x) − S(x*)| ≤ A ‖λ − λ*‖_w + C ‖λ − λ*‖_w²
-- statement:
--   **A quantitative social-cost bound: carbon-inclusive social cost is locally Lipschitz in the prices.**
--
--   Consider a traffic network with path flows $x\in\mathbb R^{\mathcal P}$ and a latency map $\tau$ that is, on the feasible flows,
--
--   1. $\mu$-strongly monotone ($\mu>0$): $\mu\|x-y\|^2\le\langle\tau(x)-\tau(y),x-y\rangle$;
--   2. $L_\tau$-Lipschitz ($L_\tau\ge0$): $\|\tau(x)-\tau(y)\|\le L_\tau\|x-y\|$.
--
--   There are $J$ externalities with constant factors $g_j$ and totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$, valued at arbitrary social costs $\sigma_j\in\mathbb R$. The carbon-inclusive social cost is
--   $$S(x)=\langle\tau(x),x\rangle+\sum_j\sigma_jG_j(x).$$
--   Fix weights $w_j>0$ and set $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$, $C_w=\sum_jw_j\|g_j\|^2$ and $K=\sqrt{C_w}/\mu$.
--
--   Let $x^*$ be a Wardrop equilibrium of the priced game at prices $\lambda^*$, and $x$ one at prices $\lambda$. Write $s=\|\lambda-\lambda^*\|_w$. Then
--   $$|S(x)-S(x^*)|\le\Bigl(L_\tau\|x^*\|+\|\tau(x^*)\|+\sum_j|\sigma_j|\,\|g_j\|\Bigr)K\,s+L_\tau K^2s^2 .$$
--
--   The bound measures how much social welfare is lost or gained when the prices deviate from a reference price vector. For example, if $\lambda^*=\sigma$ is the Pigouvian price, it bounds the welfare effect of mispricing.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g0`. Norms are Euclidean norms over all (commodity, path) pairs.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a μ-strongly monotone, L_τ-Lipschitz latency map, constant externality factors g_j, social costs σ_j and weights w_j > 0, with K = √C_w / μ and s = ‖λ − λ*‖_w: if x, x* are Wardrop equilibria at λ, λ*, then the carbon-inclusive social cost S = ⟨τ(x),x⟩ + Σ_j σ_j G_j(x) satisfies |S(x) − S(x*)| ≤ (L_τ ‖x*‖ + ‖τ(x*)‖ + Σ_j |σ_j| ‖g_j‖) K s + L_τ K² s². -/
theorem section_7_social_cost_perturbation_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 ≤ Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (σ : J → ℝ)
    (ls : J → ℝ) (xstar : N.Flow) (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (l : J → ℝ) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) l) :
    |(∑ ip, τ x ip * x ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j x) -
        (∑ ip, τ xstar ip * xstar ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j xstar)| ≤
      (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2) +
          ∑ j, |σ j| * Real.sqrt (∑ ip, g0 j ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) +
        Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) ^ 2 *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ^ 2 := by sorry

end CarbonPricingTraffic
