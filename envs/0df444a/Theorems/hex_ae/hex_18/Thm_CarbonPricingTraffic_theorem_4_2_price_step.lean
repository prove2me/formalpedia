-- Prove2me | Theorems.hex_ae.hex_18.Thm_CarbonPricingTraffic_theorem_4_2_price_step
-- name    : CarbonPricingTraffic.theorem_4_2_price_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:06.993614+00:00
-- url     : https://prove2.me/theorems/ae18fafb-6c60-539e-a3e2-0994839c4256
-- title:
--   Theorem 4.2 (proof): explicit prices strictly implement $\rho\,\frac{\alpha_j}{1-\beta_j}B_j$
-- statement:
--   Let $J$ be a finite set of externality classes with budgets $B_j>0$ and smoothness parameters $\alpha_j>0$, $\beta_j<1$. Let $y$ be a flow with
--   $$
--   U:=\sum_{j\in J}\frac{G_j(y)}{B_j}<\rho ,
--   $$
--   let $D\ge0$ (in the source $D=\max_{x\in F}\langle\tau(y),y-x\rangle$), and define the prices
--   $$
--   \lambda_j:=\frac{D+1}{(\rho-U)\,\alpha_j\,B_j}\qquad(j\in J).
--   $$
--   For a flow $x$ write $G_j(x)=\langle g_j(x),x\rangle\ge0$, $G_j(y)=\langle g_j(y),y\rangle$ and $T=\langle\tau(x),y-x\rangle$. Assume
--
--   1. the variational inequality of a Wardrop equilibrium for prices $\lambda$: $\sum_j\lambda_jG_j(x)\le T+\sum_j\lambda_j\langle g_j(x),y\rangle$;
--   2. $T\le D$;
--   3. $(\alpha_j,\beta_j)$-smoothness: $\langle g_j(x),y\rangle\le\alpha_jG_j(y)+\beta_jG_j(x)$.
--
--   Then $\lambda\ge0$,
--   $$
--   \sum_{j\in J}\frac{1-\beta_j}{\alpha_jB_j}\,G_j(x)\le\rho ,
--   \qquad\text{and}\qquad
--   G_j(x)\le\rho\,\frac{\alpha_j}{1-\beta_j}\,B_j\quad\text{for every }j.
--   $$
--   Moreover, monotonicity $\langle\tau(x)-\tau(y),x-y\rangle\ge0$ gives $\langle\tau(x),y-x\rangle\le\langle\tau(y),y-x\rangle$, which yields hypothesis 2 for $D=\max_{x\in F}\langle\tau(y),y-x\rangle$.
--
--   This is the computation behind Theorem 4.2. It shows that the explicit prices $\lambda_j$ strictly implement the relaxed budget $B'_j=\rho\,\frac{\alpha_j}{1-\beta_j}B_j$: every Wardrop equilibrium for these prices respects $B'$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2, p. 24

import Mathlib

namespace CarbonPricingTraffic

/-- **Price computation in the proof of Theorem 4.2** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 24). Let `U = ∑_j G_j(y)/B_j < ρ`,
`D ≥ 0` and `λ_j = (D + 1) / ((ρ - U) α_j B_j)`. Write `Gx_j = ⟨g_j(x), x⟩`, `Gy_j = ⟨g_j(y), y⟩`,
`Gxy_j = ⟨g_j(x), y⟩` and `T = ⟨τ(x), y - x⟩`. If the variational inequality
`∑_j λ_j Gx_j ≤ T + ∑_j λ_j Gxy_j`, the bound `T ≤ D` and the smoothness inequalities
`Gxy_j ≤ α_j Gy_j + β_j Gx_j` hold, with `α_j > 0`, `β_j < 1`, `B_j > 0` and `Gx_j ≥ 0`, then
`λ ≥ 0`, `∑_j (1 - β_j)/(α_j B_j) Gx_j ≤ ρ`, and `Gx_j ≤ ρ α_j / (1 - β_j) B_j` for every `j`.
Also, monotonicity `⟨τ(x) - τ(y), x - y⟩ ≥ 0` gives `⟨τ(x), y - x⟩ ≤ ⟨τ(y), y - x⟩`. -/
theorem theorem_4_2_price_step {J : Type} [Fintype J] (Gx Gy Gxy α β B : J → ℝ) (T D ρ : ℝ)
    (hα : ∀ j, 0 < α j) (hβ : ∀ j, β j < 1) (hB : ∀ j, 0 < B j) (hGx : ∀ j, 0 ≤ Gx j)
    (hD : 0 ≤ D) (hρ : ∑ j, Gy j / B j < ρ)
    (hVI : ∑ j, (D + 1) / ((ρ - ∑ k, Gy k / B k) * α j * B j) * Gx j ≤
      T + ∑ j, (D + 1) / ((ρ - ∑ k, Gy k / B k) * α j * B j) * Gxy j)
    (hT : T ≤ D) (hsm : ∀ j, Gxy j ≤ α j * Gy j + β j * Gx j) :
    (∀ j, 0 ≤ (D + 1) / ((ρ - ∑ k, Gy k / B k) * α j * B j)) ∧
    ∑ j, (1 - β j) / (α j * B j) * Gx j ≤ ρ ∧
    (∀ j, Gx j ≤ ρ * α j / (1 - β j) * B j) ∧
    (∀ {P : Type} [Fintype P] (τx τy x y : P → ℝ),
      0 ≤ ∑ p, (τx p - τy p) * (x p - y p) →
      ∑ p, τx p * (y p - x p) ≤ ∑ p, τy p * (y p - x p)) := by sorry

end CarbonPricingTraffic
