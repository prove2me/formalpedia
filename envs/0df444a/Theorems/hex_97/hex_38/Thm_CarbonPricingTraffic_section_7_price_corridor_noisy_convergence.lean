-- Prove2me | Theorems.hex_97.hex_38.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:37:28.880473+00:00
-- url     : https://prove2.me/theorems/973846b2-3d7d-54e8-b660-27b0d389c769
-- title:
--   Noisy corridor trial-and-error pricing converges to a corridor equilibrium
-- statement:
--   This result combines two robustness features of decentralized trial-and-error pricing: a price corridor (floor and ceiling) and errors in the measured emissions. Neither prevents convergence to a corridor equilibrium, provided the measurement errors are summable.
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j\in\mathbb R$, and price corridors $0\le\ell_j\le h_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   The regulator observes measurements $o_{k,j}$ of the emissions and updates, from any $\lambda_0\ge0$,
--   $$\lambda_{k+1,j}=\min\Big(h_j,\ \max\big(\ell_j,\ \lambda_{k,j}+\alpha(o_{k,j}-B_j)\big)\Big),\qquad\alpha\sum_j\|g_j\|^2<2\mu .$$
--   Assume the measurement errors
--   $$\nu_k=\Big(\sum_j\big(o_{k,j}-G_j(x(\lambda_k))\big)^2\Big)^{1/2}$$
--   are summable. Then there are $\bar\lambda$ with $\ell\le\bar\lambda\le h$ and $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$ such that:
--
--   1. $G_j(\bar x)\ge B_j$ whenever $\bar\lambda_j>\ell_j$;
--   2. $G_j(\bar x)\le B_j$ whenever $\bar\lambda_j<h_j$;
--   3. $\lambda_k\to\bar\lambda$;
--   4. $\|x(\lambda_k)-\bar x\|^2\to0$.
--
--   No feasibility assumption on the budgets is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; pricing rules robust to uncertain parameters); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Corridor trial-and-error pricing with noisy emission measurements converges to a corridor
equilibrium** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40: several pollutants and pricing rules robust to uncertain
parameters; Section 1, p. 3, ETS-II; Section 5.3, pp. 33–34, market equilibria of credit markets).
Let `τ` be continuous and `μ`-strongly monotone on the feasible set, `g_j` constant emission factors
of `J` pollutants with budgets `B_j`, `0 ≤ lo_j ≤ hi_j` price corridors, and
`xs l ∈ WE(τ + Σ_j l_j g_j)` for `l ≥ 0`. The regulator observes `obs_{k,j}` instead of
`G_j(x(λ_k))` and updates `λ_{k+1,j} = min(hi_j, max(lo_j, λ_{k,j} + α (obs_{k,j} − B_j)))` with
`α Σ_j ‖g_j‖² < 2μ`. If the errors `ν_k = ‖obs_k − G(x(λ_k))‖` are summable, then `λ_k` converges
to a corridor equilibrium price vector `λ̄` with equilibrium flow `x̄`, and `‖x(λ_k) − x̄‖² → 0`. -/
theorem section_7_price_corridor_noisy_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
