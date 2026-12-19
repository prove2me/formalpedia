-- Prove2me | Theorems.hex_50.hex_d6.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:24:57.583672+00:00
-- url     : https://prove2.me/theorems/50d6e993-671a-57e4-9bb4-e94dc98680bb
-- title:
--   Rate of compliance for multi-pollutant trial-and-error pricing with weighted steps
-- statement:
--   This result gives an explicit rate for decentralized trial-and-error pricing in multi-pollutant credit markets when each credit market adjusts its price with its own step weight.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). For each pollutant $j\in J$ let $g_j\in\mathbb R^P$ be constant emission factors with total emissions $G_j(x)=\sum_pg_{j,p}x_p$ and $B_j$ credits, and let $w_j>0$ be a step weight. For every price vector $l\ge0$ fix $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$, and run
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha w_j\big(G_j(x(\lambda_k))-B_j\big)\Big)$$
--   from some $\lambda_0\ge0$. Let $(x^*,\lambda^*)$ be a market equilibrium (Section 5.3), and set
--   $$C_w=\sum_jw_j\|g_j\|^2,\qquad c=\alpha(2\mu-\alpha C_w)>0,\qquad D_0=\|\lambda_0-\lambda^*\|_w^2=\sum_j\frac{(\lambda_{0,j}-\lambda^*_j)^2}{w_j}.$$
--   Then for every $n\ge1$ there is a round $k<n$ with:
--
--   1. $c\,n\,\|x(\lambda_k)-x^*\|^2\le D_0$;
--   2. $c\,n\,\big(\max(0,G_j(x(\lambda_k))-B_j)\big)^2\le\|g_j\|^2D_0$ for every pollutant $j$.
--
--   So within $n$ rounds, the best round violates every budget by at most $\|g_j\|\sqrt{D_0/(cn)}=O(1/\sqrt n)$. With $w\equiv1$ this is the compliance rate for a common step. The weights enter only through $C_w$ and the weighted initial distance $D_0$.
--
--   **Formalization Note.** Norms are written as (weighted) sums of squares. The step for pollutant $j$ is `α * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Weighted multi-pollutant trial-and-error pricing with steps `α w_j` and `c = α (2μ − α ∑_j w_j ‖g_j‖²) > 0`: for every `n ≥ 1` some round `k < n` has `c n ‖x(λ_k) − x*‖² ≤ ‖λ_0 − λ*‖_w²` and `c n (max(0, G_j(x(λ_k)) − B_j))² ≤ ‖g_j‖² ‖λ_0 − λ*‖_w²` for every pollutant `j` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 5.3, pp. 33–34; Section 7, p. 40). -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (α : ℝ) (hα : 0 < α)
    (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (n : ℕ) (hn : 0 < n) :
    ∃ k < n,
      α * (2 * μ - α * ∑ j, w j * ∑ ip, g j ip ^ 2) * n * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        ∑ j, (lam 0 j - ls j) ^ 2 / w j ∧
      ∀ j, α * (2 * μ - α * ∑ j, w j * ∑ ip, g j ip ^ 2) * n *
          (max 0 (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)) ^ 2 ≤
        (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
