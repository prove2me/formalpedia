-- Prove2me | Theorems.hex_c2.hex_93.Thm_CarbonPricingTraffic_section_7_trial_and_error_cap_violation_rate
-- name    : CarbonPricingTraffic.section_7_trial_and_error_cap_violation_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:49:56.054457+00:00
-- url     : https://prove2.me/theorems/c293f5c1-8cbc-58d3-8855-c6715d3c25bf
-- title:
--   Cap violations vanish geometrically under weighted trial-and-error pricing
-- statement:
--   **Cap violations vanish geometrically under weighted trial-and-error pricing.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ on the feasible flows ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$ and caps $B_j$. Let $x(\lambda)$ be a Wardrop equilibrium at nonnegative prices $\lambda$, and let $(\lambda^*,x^*)$ be an equilibrium price satisfying the caps, $G_j(x^*)\le B_j$, with complementary slackness. Fix weights $w_j>0$, a step size $\alpha>0$ and $\kappa$ such that:
--
--   1. the emission response is $\kappa$-strong in the weighted norm, i.e. $\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\sum_j(\lambda_j-\lambda^*_j)^2/w_j$ for all $\lambda\ge0$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$, where $C_w=\sum_jw_j\|g_j\|^2$.
--
--   Run the weighted trial-and-error update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\;\lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}$$
--   from $\lambda^0\ge0$, and write $D_0=\sum_j(\lambda^0_j-\lambda^*_j)^2/w_j$. Then for every $n$ and every pollutant $j$,
--   $$G_j\bigl(x(\lambda^n)\bigr)\le B_j+\frac{\|g_j\|\sqrt{C_w}}{\mu}\sqrt{(1-\alpha\kappa)^nD_0}.$$
--
--   This gives an explicit, per-pollutant guarantee on how far the induced emissions can exceed their caps during the adjustment process. The excess decays geometrically at rate $(1-\alpha\kappa)^{n/2}$, so a regulator can compute in advance how many rounds are needed to meet each cap up to a prescribed tolerance.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`, and the hypotheses are exactly those of the weighted multi-pollutant linear-rate theorem.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the weighted multi-pollutant linear-rate theorem, with D_0 = Σ_j (λ⁰_j − λ*_j)²/w_j and C_w = Σ_j w_j ‖g_j‖²: for every n and j, G_j(x(λⁿ)) ≤ B_j + (‖g_j‖ √C_w / μ) √((1 − α κ)ⁿ D_0). -/
theorem section_7_trial_and_error_cap_violation_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n j, Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ B j +
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ *
        Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
