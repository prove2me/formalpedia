-- Prove2me | Theorems.hex_8f.hex_91.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_steps_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_variable_steps_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:55:52.630472+00:00
-- url     : https://prove2.me/theorems/8f91133c-0ad0-5af9-9428-bd132fa2e22c
-- title:
--   Price corridor, noisy measurements, variable steps: Lagrangian gap of the weighted average
-- statement:
--   This result extends the Lagrangian-gap primal recovery of trial-and-error pricing with a price corridor (Section 7) to the case where the regulator updates prices from noisy emission measurements, with arbitrary positive step sizes $\alpha_k$. Noise enters the bound only through one extra term: the step-weighted correlation between the price error and the measurement error. No assumption on the noise is needed.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   In round $k$ the regulator observes an arbitrary emission vector $o^k\in\mathbb R^J$ (a measurement of $G(x(\lambda^k))$) and runs the corridor-clamped update with steps $\alpha_k>0$ from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\bigl\{\underline\lambda_j,\ \lambda^k_j+\alpha_k\bigl(o^k_j-B_j\bigr)\bigr\}\Bigr\},$$
--   and write $\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j(G_j(y)-G_j(x^*))$ for the Lagrangian at the equilibrium price, normalized so that $\mathcal L(x^*)=\Phi(x^*)$. Then:
--
--   1. every iterate satisfies $\mathcal L(x(\lambda^k))\ge\Phi(x^*)$;
--   2. for every $n\ge1$, with $A_n=\sum_{k=0}^{n-1}\alpha_k$ and the step-weighted average $\bar x^n=\frac1{A_n}\sum_{k=0}^{n-1}\alpha_k\,x(\lambda^k)$,
--   $$A_n\,\bigl(\mathcal L(\bar x^n)-\Phi(x^*)\bigr)\ \le\ \frac{\|\lambda^0-\lambda^*\|^2}{2}+\frac12\sum_{k=0}^{n-1}\alpha_k^2\,\bigl\|o^k-B\bigr\|^2+\sum_{k=0}^{n-1}\alpha_k\bigl\langle\lambda^k-\lambda^*,\ o^k-G(x(\lambda^k))\bigr\rangle .$$
--
--   With exact measurements ($o^k=G(x(\lambda^k))$) the last term vanishes and the bound is the noise-free variable-step Lagrangian gap. In general, by Cauchy–Schwarz the last term is at most $\sum_k\alpha_k\|\lambda^k-\lambda^*\|\,\|o^k-G(x(\lambda^k))\|$. When the step-weighted measurement errors are summable and the prices stay bounded, noise therefore adds only $O(1)$, and the averaged Lagrangian gap still tends to $0$ whenever $\sum_k\alpha_k=\infty$ and $\sum_k\alpha_k^2/\sum_k\alpha_k\to0$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The observations are an arbitrary sequence `obs`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The weighted average is written coordinatewise as `(∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Primal recovery for corridor-clamped trial-and-error pricing from arbitrary emission observations `obs` with variable steps `α_k > 0`: with `𝓛(y) = Φ(y) + λ*·(G(y) − G(x*))` at a corridor equilibrium `(λ*, x*)`, every iterate has `𝓛(x(λᵏ)) ≥ Φ(x*)`, and for `n ≥ 1`, `A_n = ∑_{k<n} α_k` and `x̄ⁿ = A_n⁻¹ ∑_{k<n} α_k x(λᵏ)`, `A_n (𝓛(x̄ⁿ) − Φ(x*)) ≤ ‖λ⁰ − λ*‖² / 2 + (1/2) ∑_{k<n} α_k² ‖obs_k − B‖² + ∑_{k<n} α_k ⟨λᵏ − λ*, obs_k − G(x(λᵏ))⟩` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_variable_steps_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j)))) :
    (∀ k, Φ xstar ≤ Φ (xs (lam k)) + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
      Inst.totalExt (Inst.constExt g) j xstar)) ∧
    ∀ n : ℕ, 0 < n →
      let A : ℝ := ∑ k ∈ Finset.range n, α k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
      A * (Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
        Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar) ≤
        (∑ j, (lam 0 j - ls j) ^ 2) / 2 +
          (∑ k ∈ Finset.range n, α k ^ 2 * ∑ j, (obs k j - B j) ^ 2) / 2 +
          ∑ k ∈ Finset.range n, α k * ∑ j, (lam k j - ls j) *
            (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by sorry

end CarbonPricingTraffic
