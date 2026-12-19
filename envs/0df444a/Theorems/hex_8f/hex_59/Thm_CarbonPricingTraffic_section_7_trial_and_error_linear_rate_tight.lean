-- Prove2me | Theorems.hex_8f.hex_59.Thm_CarbonPricingTraffic_section_7_trial_and_error_linear_rate_tight
-- name    : CarbonPricingTraffic.section_7_trial_and_error_linear_rate_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:47.349119+00:00
-- url     : https://prove2.me/theorems/8f59943b-81ea-52d0-ac15-a0c11b2ec9df
-- title:
--   The linear rate of trial-and-error pricing is attained
-- statement:
--   This example shows that the geometric convergence rate of trial-and-error carbon pricing cannot be improved.
--
--   Consider one commodity with demand $1$, two parallel paths with travel times $\tau_p(x)=x_p$ (so $\mu=1$), emission factors $g=(1,0)$ (so $\|g\|^2=1$ and $G(x)=x_0$), and budget $B=1/4$. The minimal implementing price is $m=1/2$. Fix a step size $\alpha\in(0,1]$, so that $\alpha\|g\|^2\le\mu$, any choice of equilibria $x(t)\in\mathrm{WE}(\tau+tg)$, and the trial-and-error prices
--   $$\lambda_0=0,\qquad\lambda_{k+1}=\max\Big(0,\ \lambda_k+\alpha\big(G(x(\lambda_k))-\tfrac14\big)\Big).$$
--   Then:
--
--   1. emissions respond at rate $\kappa=1/2$ below $m$:
--   $$G(x(s))-G(x(t))\ge\tfrac12(t-s)\qquad(0\le s\le t\le\tfrac12);$$
--   2. the price gap equals the geometric bound exactly:
--   $$\tfrac12-\lambda_k=\Big(1-\frac{\alpha}{2}\Big)^k\cdot\tfrac12\qquad\text{for all }k.$$
--
--   So the bound $m-\lambda_k\le(1-\alpha\kappa)^km$ holds with equality here, and its contraction factor $1-\alpha\kappa$ is best possible.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The linear rate of trial-and-error pricing is attained** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, robust pricing
rules; Lemma 4.1, p. 25). One commodity with demand `1`, two parallel paths with `τ_p(x) = x_p`
(`1`-strongly monotone), emission factors `g = (1, 0)` (`‖g‖² = 1`), and budget `B = 1/4`; the
minimal implementing price is `m = 1/2`. For every step `α ∈ (0, 1]` (so `α ‖g‖² ≤ μ`), every
selection `xs t ∈ WE(τ + t g)` and the trial-and-error prices `λ₀ = 0`,
`λ_{k+1} = max(0, λ_k + α (G(x(λ_k)) − 1/4))`:
1. emissions respond at rate `κ = 1/2` below `m`: `G(x(s)) − G(x(t)) ≥ (t − s)/2` for
   `0 ≤ s ≤ t ≤ 1/2`;
2. the price gap equals the geometric bound exactly: `1/2 − λ_k = (1 − α/2)^k · 1/2`. -/
theorem section_7_trial_and_error_linear_rate_tight :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ xs : ℝ → N.Flow, (∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t) →
      ∀ lam : ℕ → ℝ, lam 0 = 0 →
        (∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - 1 / 4))) →
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 / 2 →
          1 / 2 * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t)) ∧
        ∀ k : ℕ, 1 / 2 - lam k = (1 - α * (1 / 2)) ^ k * (1 / 2) := by sorry

end CarbonPricingTraffic
