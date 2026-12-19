-- Prove2me | Theorems.hex_64.hex_2c.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_stopping_rule_flow_guarantee
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_stopping_rule_flow_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:06:52.590827+00:00
-- url     : https://prove2.me/theorems/642c0cdb-5854-52bd-bb65-cdaaeb80679a
-- title:
--   Corridor pricing with separate step sizes: the stopping rule certifies the flow
-- statement:
--   **Corridor pricing with separate step sizes: the stopping rule certifies the traffic flow.**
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
--   1. **(flow guarantee)** whenever $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le(1-q)\varepsilon$, we have
--   $$\mu\,\|x(\lambda^n)-x^*\|\le\sqrt{C_w}\,\varepsilon;$$
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|_{w^{-1}}\le(1-q)\varepsilon$.
--
--   So for corridor pricing with per-pollutant steps, the weighted stopping rule certifies that the traffic pattern is within $\sqrt{C_w}\,\varepsilon/\mu$ of the corridor-equilibrium flow.
--
--   **Formalization Note** Norms are written as square roots of (weighted) sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Flow guarantee of the weighted corridor stopping rule: with clamped steps `α w_j`, the weighted norm `‖v‖ = √(∑ v_j²/w_j)`, `κ > 0`, `q = √(1 − α κ)` and `C_w = ∑_j w_j ‖g_j‖²`, for every `ε > 0`, (1) `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε` implies `μ ‖x(λ_n) − x*‖ ≤ √C_w ε`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε`. -/
theorem section_7_price_corridor_separate_steps_stopping_rule_flow_guarantee (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
        μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
          Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * ε) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤
        (1 - Real.sqrt (1 - α * κ)) * ε) := by sorry

end CarbonPricingTraffic
