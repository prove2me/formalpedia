-- Prove2me | Theorems.hex_b8.hex_3e.Thm_CarbonPricingTraffic_section_7_trial_and_error_large_step_cycles
-- name    : CarbonPricingTraffic.section_7_trial_and_error_large_step_cycles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:03:12.246369+00:00
-- url     : https://prove2.me/theorems/b83e08b0-1297-5792-9ccc-a464917ee51b
-- title:
--   With too large a step, trial-and-error pricing cycles
-- statement:
--   This example shows that without a step-size restriction, trial-and-error carbon pricing need not converge at all.
--
--   Consider one commodity with demand $1$, two parallel paths with travel times $\tau_p(x)=x_p$ (so $\mu=1$), emission factors $g=(1,0)$ (so $\|g\|^2=1$ and $G(x)=x_0$), and budget $B=1/4$. The minimal implementing price is $1/2$. Take step size $\alpha=8$, so that $\alpha\|g\|^2=8>\mu$. For any choice of equilibria $x(t)\in\mathrm{WE}(\tau+tg)$, the trial-and-error prices
--   $$\lambda_0=0,\qquad\lambda_{k+1}=\max\Big(0,\ \lambda_k+8\big(G(x(\lambda_k))-\tfrac14\big)\Big)$$
--   satisfy
--   $$\lambda_{2k}=0,\qquad\lambda_{2k+1}=2\qquad\text{for all }k,$$
--   and in particular $(\lambda_k)$ does not converge.
--
--   At price $0$ the polluting path carries half the traffic, so the price jumps to $2$. At price $2$ nobody uses the polluting path, so the price falls back to $0$. Together with the overshoot example, this shows that a step-size condition such as $\alpha\|g\|^2\le\mu$ is essential for trial-and-error pricing to work.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules); Definition 2.2, p. 9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **With too large a step, trial-and-error pricing cycles forever** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, robust
pricing rules; Definition 2.2, p. 9). One commodity with demand `1`, two parallel paths with
`τ_p(x) = x_p` (`1`-strongly monotone), emission factors `g = (1, 0)` (`‖g‖² = 1`), budget
`B = 1/4` (minimal implementing price `1/2`). With step `α = 8` (so `α ‖g‖² = 8 > μ = 1`), every
trial-and-error sequence `λ₀ = 0`, `λ_{k+1} = max(0, λ_k + 8 (G(x(λ_k)) − 1/4))`, for any selection
`xs t ∈ WE(τ + t g)`, alternates `λ_{2k} = 0`, `λ_{2k+1} = 2`, and therefore does not converge. -/
theorem section_7_trial_and_error_large_step_cycles :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    ∀ xs : ℝ → N.Flow, (∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t) →
      ∀ lam : ℕ → ℝ, lam 0 = 0 →
        (∀ k, lam (k + 1) = max 0 (lam k + 8 * (N.G1 g (xs (lam k)) - 1 / 4))) →
        (∀ k, lam (2 * k) = 0 ∧ lam (2 * k + 1) = 2) ∧
        ¬ ∃ L : ℝ, Filter.Tendsto lam Filter.atTop (nhds L) := by sorry

end CarbonPricingTraffic
