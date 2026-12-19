-- Prove2me | Theorems.hex_d9.hex_5a.Thm_CarbonPricingTraffic_lemma_4_1_weighted_lipschitz
-- name    : CarbonPricingTraffic.lemma_4_1_weighted_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:10:19.28177+00:00
-- url     : https://prove2.me/theorems/d95a5e9f-96ee-521d-869b-2c0390158ad0
-- title:
--   Weighted Lipschitz bounds: μ‖x₂ − x₁‖ ≤ √C_w ‖l₂ − l₁‖_w and μ|G_j(x₂) − G_j(x₁)| ≤ ‖g_j‖ √C_w ‖l₂ − l₁‖_w
-- statement:
--   **Weighted Lipschitz bounds for equilibrium flows and emissions as functions of the prices.**
--
--   Consider a traffic network with path flows $x\in\mathbb R^{\mathcal P}$ and a latency map $\tau$ that is $\mu$-strongly monotone on the feasible flows ($\mu>0$): $\mu\|x-y\|^2\le\langle\tau(x)-\tau(y),x-y\rangle$. There are $J$ externalities with constant factors $g_j\in\mathbb R^{\mathcal P}$ and totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$; write $\|g_j\|=\bigl(\sum_{i,p}g_{j,(i,p)}^2\bigr)^{1/2}$.
--
--   Fix weights $w_j>0$, and write
--   $$\|v\|_w=\Bigl(\sum_j\frac{v_j^2}{w_j}\Bigr)^{1/2},\qquad C_w=\sum_jw_j\|g_j\|^2 .$$
--   Let $x_1$ and $x_2$ be Wardrop equilibria of the priced game at price vectors $l_1$ and $l_2$. Then:
--
--   1. (flows)
--   $$\mu\,\|x_2-x_1\|\le\sqrt{C_w}\,\|l_2-l_1\|_w ;$$
--   2. (emissions) for every $j$,
--   $$\mu\,\bigl|G_j(x_2)-G_j(x_1)\bigr|\le\|g_j\|\sqrt{C_w}\,\|l_2-l_1\|_w .$$
--
--   The weighted norm $\|\cdot\|_w$ is the one in which weighted trial-and-error pricing with steps $\alpha w_j$ contracts, so these bounds convert every price estimate for such schemes (linear rates, noise neighbourhoods, stopping rules) directly into flow and emission estimates. With all weights equal to $1$ they reduce to the unweighted Lipschitz bounds of Lemma 4.1.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g0`. No sign condition on the prices is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For a μ-strongly monotone latency map, constant externality factors g_j, and weights w_j > 0 with C_w = Σ_j w_j ‖g_j‖² and ‖v‖_w = √(Σ_j v_j² / w_j): if x₁, x₂ are Wardrop equilibria at prices l₁, l₂, then μ ‖x₂ − x₁‖ ≤ √C_w ‖l₂ − l₁‖_w and μ |G_j(x₂) − G_j(x₁)| ≤ ‖g_j‖ √C_w ‖l₂ − l₁‖_w for every j. -/
theorem lemma_4_1_weighted_lipschitz (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    μ * Real.sqrt (∑ ip, (x₂ ip - x₁ ip) ^ 2) ≤
        Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ j, (l₂ j - l₁ j) ^ 2 / w j) ∧
      ∀ j, μ * |Inst.totalExt (Inst.constExt g0) j x₂ - Inst.totalExt (Inst.constExt g0) j x₁| ≤
        Real.sqrt (∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) *
          Real.sqrt (∑ j, (l₂ j - l₁ j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
