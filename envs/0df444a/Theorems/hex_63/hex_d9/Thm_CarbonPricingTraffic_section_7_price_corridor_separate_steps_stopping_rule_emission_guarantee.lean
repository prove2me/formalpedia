-- Prove2me | Theorems.hex_63.hex_d9.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_stopping_rule_emission_guarantee
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_stopping_rule_emission_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:10:16.731348+00:00
-- url     : https://prove2.me/theorems/63d90955-b108-5b81-b22f-9213e8f761ac
-- title:
--   Corridor pricing with separate steps: at the stopping time emissions are near equilibrium
-- statement:
--   **Corridor pricing with separate step sizes: at the stopping time, emissions are close to their equilibrium levels.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. Pollutant $j$ has step size $\alpha w_j$, with $w_j>0$. Write
--   $$\|\lambda\|_{w^{-1}}=\Bigl(\sum_j\lambda_j^2/w_j\Bigr)^{1/2},\qquad C_w=\sum_jw_j\|g_j\|^2 .$$
--   For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Assume $\kappa>0$ and, for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_{w^{-1}}^2 .$$
--   Assume also $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$. Run the clamped update
--   $$\lambda^{k+1}_j=\min\bigl\{h_j,\ \max\{\ell_j,\ \lambda^k_j+\alpha w_j(G_j(x(\lambda^k))-B_j)\}\bigr\}$$
--   from $\lambda^0\ge0$. Let $q=\sqrt{1-\alpha\kappa}$ and fix $\varepsilon>0$. Then:
--
--   1. **(emission guarantee)** whenever $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le(1-q)\varepsilon$, every pollutant $j$ satisfies
--   $$\mu\,\bigl|G_j(x(\lambda^n))-G_j(x^*)\bigr|\le\|g_j\|\sqrt{C_w}\,\varepsilon;$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le(1-q)\varepsilon$.
--
--   In a corridor system, the benchmark for emissions is the corridor-equilibrium level $G_j(x^*)$, which may differ from $B_j$ when a floor or ceiling binds. At the stopping time, emissions are within $\|g_j\|\sqrt{C_w}\,\varepsilon/\mu$ of it.
--
--   **Formalization Note** Norms are written as square roots of (weighted) sums of squares. $\|g_j\|=\sqrt{\sum_pg_{j,p}^2}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Emission guarantee of the weighted corridor stopping rule: with clamped steps `α w_j`, the weighted norm `‖v‖ = √(∑ v_j²/w_j)`, `κ > 0`, `q = √(1 − α κ)` and `C_w = ∑_j w_j ‖g_j‖²`, for every `ε > 0`, (1) `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε` implies `μ |G_j(x(λ_n)) − G_j(x*)| ≤ ‖g_j‖ √C_w ε` for every `j`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε`. -/
theorem section_7_price_corridor_separate_steps_stopping_rule_emission_guarantee (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ ε > 0,
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ (1 - Real.sqrt (1 - α * κ)) * ε →
        ∀ j, μ * |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
            Inst.totalExt (Inst.constExt g) j xstar| ≤
          Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * ε) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤
        (1 - Real.sqrt (1 - α * κ)) * ε) := by sorry

end CarbonPricingTraffic
