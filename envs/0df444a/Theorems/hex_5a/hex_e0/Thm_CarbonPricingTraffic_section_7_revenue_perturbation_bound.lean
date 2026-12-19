-- Prove2me | Theorems.hex_5a.hex_e0.Thm_CarbonPricingTraffic_section_7_revenue_perturbation_bound
-- name    : CarbonPricingTraffic.section_7_revenue_perturbation_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:34:24.496727+00:00
-- url     : https://prove2.me/theorems/5ae03f82-9b90-562b-b430-34f2099d15c6
-- title:
--   Revenue perturbation bound: |R − R*| ≤ A ‖λ − λ*‖_w + C ‖λ − λ*‖_w²
-- statement:
--   **A quantitative revenue bound: the regulator's revenue is locally Lipschitz in the prices, with explicit constants in the weighted norm.**
--
--   Consider a traffic network with path flows $x\in\mathbb R^{\mathcal P}$ and a $\mu$-strongly monotone latency map $\tau$ on the feasible flows ($\mu>0$). There are $J$ externalities with constant factors $g_j$ and totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$; write $\|g_j\|=\bigl(\sum_{i,p}g_{j,(i,p)}^2\bigr)^{1/2}$. Fix weights $w_j>0$ and set
--   $$\|v\|_w=\Bigl(\sum_j\frac{v_j^2}{w_j}\Bigr)^{1/2},\qquad C_w=\sum_jw_j\|g_j\|^2,\qquad L_j=\frac{\|g_j\|\sqrt{C_w}}{\mu}.$$
--
--   Let $x^*$ be a Wardrop equilibrium of the priced game at prices $\lambda^*$, and $x$ one at prices $\lambda$. Write $s=\|\lambda-\lambda^*\|_w$. Then the revenues $R=\sum_j\lambda_jG_j(x)$ and $R^*=\sum_j\lambda^*_jG_j(x^*)$ satisfy
--   $$|R-R^*|\le\Bigl(\sum_j\bigl(\sqrt{w_j}\,|G_j(x^*)|+|\lambda^*_j|\,L_j\bigr)\Bigr)\,s+\Bigl(\sum_j\sqrt{w_j}\,L_j\Bigr)\,s^2 .$$
--
--   The bound turns every price-error estimate into a revenue-error estimate. For example, under a linear rate $s_n\le q^ns_0$ the revenue converges geometrically, at rate $q^n$, to $R^*$, which equals the cap-based revenue $\sum_j\lambda^*_jB_j$ under complementary slackness.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g0`. No sign condition on the prices is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a μ-strongly monotone latency map, constant externality factors g_j and weights w_j > 0, with L_j = ‖g_j‖ √C_w / μ and s = ‖λ − λ*‖_w: if x, x* are Wardrop equilibria at λ, λ*, then |Σ_j λ_j G_j(x) − Σ_j λ*_j G_j(x*)| ≤ (Σ_j (√w_j |G_j(x*)| + |λ*_j| L_j)) s + (Σ_j √w_j L_j) s². -/
theorem section_7_revenue_perturbation_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (ls : J → ℝ) (xstar : N.Flow) (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (l : J → ℝ) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) l) :
    |∑ j, l j * Inst.totalExt (Inst.constExt g0) j x -
        ∑ j, ls j * Inst.totalExt (Inst.constExt g0) j xstar| ≤
      (∑ j, (Real.sqrt (w j) * |Inst.totalExt (Inst.constExt g0) j xstar| +
          |ls j| * (Real.sqrt (∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g0 i ip ^ 2) / μ))) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) +
        (∑ j, Real.sqrt (w j) *
          (Real.sqrt (∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g0 i ip ^ 2) / μ)) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ^ 2 := by sorry

end CarbonPricingTraffic
