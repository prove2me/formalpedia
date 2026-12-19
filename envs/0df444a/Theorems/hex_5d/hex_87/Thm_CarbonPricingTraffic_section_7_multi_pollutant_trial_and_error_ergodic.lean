-- Prove2me | Theorems.hex_5d.hex_87.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_ergodic
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:46.800502+00:00
-- url     : https://prove2.me/theorems/5d876d21-1d4b-55f2-a86f-d689e816c2af
-- title:
--   Time-averaged flows of multi-pollutant trial-and-error pricing: an $O(1/\sqrt n)$ rate
-- statement:
--   This result gives an explicit convergence rate for the time-averaged traffic flow under decentralized trial-and-error pricing of several pollutants. Equivalently, it bounds the average emissions over the first $n$ rounds.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Let $(\lambda^*,x^*)$ be a market equilibrium: $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$, $\lambda^*\ge0$, $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   From any $\lambda_0\ge0$, run
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha\big(G_j(x(\lambda_k))-B_j\big)\Big),$$
--   with $\alpha>0$ and $\alpha C\le2\mu$, where $C=\sum_j\|g_j\|^2$. Let $c=\alpha(2\mu-\alpha C)\ge0$. For $n\ge1$ let
--   $$\bar x_n=\frac1n\sum_{k=0}^{n-1}x(\lambda_k)$$
--   be the time-averaged flow, so that $G_j(\bar x_n)$ is the average of the emissions observed in the first $n$ rounds. Then:
--
--   1. $n\,c\,\|\bar x_n-x^*\|^2\le\|\lambda_0-\lambda^*\|^2$;
--   2. for every pollutant $j$,
--   $$n\,c\,\big(\max\{0,\ G_j(\bar x_n)-B_j\}\big)^2\le\|g_j\|^2\,\|\lambda_0-\lambda^*\|^2 .$$
--
--   When $\alpha C<2\mu$, the averaged flow is therefore within $O(1/\sqrt n)$ of the market-equilibrium flow, and the average emissions exceed each budget by at most $O(1/\sqrt n)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Time-averaged flows of multi-pollutant trial-and-error pricing: an `O(1/√n)` rate**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 7, p. 40: several pollutants and robust pricing rules; Section 5.3, pp. 33–34, market
equilibria of credit markets). Let `τ` be `μ`-strongly monotone on the feasible set, `g_j` constant
emission factors of `J` pollutants with budgets `B_j`, `xs l ∈ WE(τ + Σ_j l_j g_j)` for `l ≥ 0`, and
`(λ*, x*)` a market equilibrium. Run `λ_{k+1,j} = max(0, λ_{k,j} + α (G_j(x(λ_k)) − B_j))` with
`α C ≤ 2μ`, `C = Σ_j ‖g_j‖²`, and let `c = α (2μ − α C)`. For `n ≥ 1` let `x̄_n` be the time average
of `x(λ_0), …, x(λ_{n−1})`. Then `n c ‖x̄_n − x*‖² ≤ ‖λ_0 − λ*‖²`, and for every pollutant the
budget violation of the averaged flow satisfies
`n c (max(0, G_j(x̄_n) − B_j))² ≤ ‖g_j‖² ‖λ_0 − λ*‖²`. -/
theorem section_7_multi_pollutant_trial_and_error_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (n : ℕ) (hn : 0 < n) :
    let c := α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2)
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 ∧
    ∀ j, (n : ℝ) * c * (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
