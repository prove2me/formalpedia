-- Prove2me | Theorems.hex_a0.hex_09.Thm_CarbonPricingTraffic_section_7_price_corridor_cocoercive_extended_step_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_cocoercive_extended_step_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:43:24.627096+00:00
-- url     : https://prove2.me/theorems/a0093f5f-84cc-5571-9718-648d07447f18
-- title:
--   Corridor pricing: linear rate for steps $\alpha C \le 2\mu$
-- statement:
--   This result gives a linear (geometric) convergence rate for trial-and-error pricing inside a price corridor for every step size $\alpha$ with $\alpha C\le2\mu$, with an explicit contraction factor depending on the step. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Assume the emission response is strongly monotone in prices with modulus $\kappa$: for every $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\ \le\ -\kappa\,\|\lambda-\lambda^*\|^2 .$$
--   Run the clamped update with a constant step $\alpha>0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\},$$
--   where $\alpha C\le2\mu$, and set
--   $$\rho=\alpha\kappa\Bigl(2-\frac{\alpha C}{\mu}\Bigr),$$
--   assuming $\rho\le1$. Then, for every $n$,
--   $$\|\lambda^n-\lambda^*\|^2\ \le\ (1-\rho)^n\,\|\lambda^0-\lambda^*\|^2 .$$
--
--   This extends the admissible step range of the corridor scheme from $\alpha C\le\mu$ to $\alpha C\le2\mu$, the classical range for projected gradient methods with co-coercive operators. At $\alpha=\mu/C$ the factor is $1-\kappa\mu/C$. For $\kappa\ge0$ and $\alpha C\le\mu$ we have $\rho\ge\alpha\kappa$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The initial price $\lambda^0\ge0$ need not lie in the corridor. The condition $\rho\le1$ is stated explicitly.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For every step `α` with `α C ≤ 2μ`, corridor-clamped trial-and-error pricing satisfies `‖λⁿ - λ*‖² ≤ (1 - ρ)ⁿ ‖λ⁰ - λ*‖²` with `ρ = ακ(2 - αC/μ)`, provided `ρ ≤ 1`. -/
theorem section_7_price_corridor_cocoercive_extended_step_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α)
    (hακ : α * κ * (2 - α * (∑ j, ∑ ip, g j ip ^ 2) / μ) ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤
      (1 - α * κ * (2 - α * (∑ j, ∑ ip, g j ip ^ 2) / μ)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
