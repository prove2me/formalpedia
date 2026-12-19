-- Prove2me | Theorems.hex_d6.hex_ba.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_cocoercive_extended_step_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_cocoercive_extended_step_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:48:03.788602+00:00
-- url     : https://prove2.me/theorems/d6ba72b4-d2cf-5496-9a99-bd7e8d282d87
-- title:
--   Noisy weighted corridor pricing: linear rate for steps $\alpha C_w \le 2\mu$
-- statement:
--   **Noisy weighted corridor pricing converges geometrically to a neighbourhood of the corridor price for every step with $\alpha C_w\le2\mu$.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Fix weights $w_j>0$ and a step $\alpha>0$. The regulator observes noisy emissions $o^k$ and runs the weighted clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j(o^k_j-B_j)\bigr\}\Bigr\},\qquad\lambda^0\ge0 .$$
--   Measure prices in $\|\lambda\|_w=(\sum_j\lambda_j^2/w_j)^{1/2}$ and emission errors in the dual norm $\|e\|_w^*=(\sum_jw_je_j^2)^{1/2}$. Let $C_w=\sum_jw_j\|g_j\|^2$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha C_w\le2\mu$ and $\rho:=\alpha\kappa(2-\alpha C_w/\mu)\le1$;
--   3. $\|o^k-G(x(\lambda^k))\|_w^*\le V$ for all $k$.
--
--   Then, with $q=\sqrt{1-\rho}$, for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w\le q^n\|\lambda^0-\lambda^*\|_w+\alpha V\sum_{i<n}q^i .$$
--
--   This is the robust version of the weighted linear rate for the price-corridor scheme of Section 7: measurement errors only shift the limit region by $O(\alpha V/(1-q))$. This extends the step range from $\alpha C_w\le\mu$ to $\alpha C_w\le2\mu$; for $\kappa\ge0$ and $\alpha C_w\le\mu$ the factor $q$ is at most $\sqrt{1-\alpha\kappa}$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With step weights `w`, observation errors bounded by `V` in the dual weighted norm, and any step `α` with `α C_w ≤ 2μ`, corridor-clamped trial-and-error pricing satisfies `‖λⁿ - λ*‖_w ≤ qⁿ ‖λ⁰ - λ*‖_w + αV ∑_{i<n} qⁱ` with `q = √(1 - ρ)`, `ρ = ακ(2 - αC_w/μ) ≤ 1`. -/
theorem section_7_price_corridor_noisy_separate_steps_cocoercive_extended_step_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α)
    (hακ : α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)) ^ i := by sorry

end CarbonPricingTraffic
