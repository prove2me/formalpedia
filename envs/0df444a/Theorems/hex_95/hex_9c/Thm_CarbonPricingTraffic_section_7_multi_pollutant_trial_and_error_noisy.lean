-- Prove2me | Theorems.hex_95.hex_9c.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:08.25674+00:00
-- url     : https://prove2.me/theorems/959c7d97-05e5-5023-b3e1-5e0cd2422d4c
-- title:
--   Multi-pollutant trial-and-error pricing with noisy emission measurements
-- statement:
--   This result shows that trial-and-error pricing with several pollutants tolerates errors in the measured emissions, as long as the errors are summable over time.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Let $(\lambda^*,x^*)$ be a market equilibrium: $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$, $\lambda^*\ge0$, $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Instead of the true emissions $G_j(x(\lambda_k))$, the regulator observes measurements $o_{k,j}$ and updates, from any $\lambda_0\ge0$,
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha(o_{k,j}-B_j)\big).$$
--   Let
--   $$\nu_k=\Big(\sum_j\big(o_{k,j}-G_j(x(\lambda_k))\big)^2\Big)^{1/2}$$
--   be the size of the measurement error in round $k$, assume $\sum_k\nu_k<\infty$, and write $C=\sum_j\|g_j\|^2$. Then:
--
--   1. if $\alpha C\le2\mu$, the price error grows at most by the accumulated noise:
--   $$\|\lambda_n-\lambda^*\|\le\|\lambda_0-\lambda^*\|+\alpha\sum_{k<n}\nu_k\qquad\text{for all }n;$$
--   2. if $\alpha C<2\mu$, the flows converge to the market-equilibrium flow: $\|x(\lambda_k)-x^*\|^2\to0$.
--
--   So summable measurement errors do not destroy the convergence of the decentralized price update.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; pricing rules robust to uncertain parameters); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Multi-pollutant trial-and-error pricing with noisy emission measurements** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40:
several pollutants and pricing rules robust to uncertain parameters; Section 5.3, pp. 33–34, market
equilibria of credit markets). Let `τ` be `μ`-strongly monotone on the feasible set, `g_j` constant
emission factors of `J` pollutants with budgets `B_j`, `xs l ∈ WE(τ + Σ_j l_j g_j)` for `l ≥ 0`,
and `(λ*, x*)` a market equilibrium. The regulator observes `obs_{k,j}` instead of the true
emissions `G_j(x(λ_k))` and updates `λ_{k+1,j} = max(0, λ_{k,j} + α (obs_{k,j} − B_j))`. Let
`ν_k = ‖obs_k − G(x(λ_k))‖` (Euclidean) be summable. If `α Σ_j ‖g_j‖² ≤ 2μ`, then
`‖λ_n − λ*‖ ≤ ‖λ_0 − λ*‖ + α Σ_{k<n} ν_k`; if `α Σ_j ‖g_j‖² < 2μ`, then
`‖x(λ_k) − x*‖² → 0`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    (α * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ → ∀ n,
      Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
        α * ∑ k ∈ Finset.range n,
          Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    (α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
