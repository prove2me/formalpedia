-- Prove2me | Theorems.hex_ae.hex_d1.Thm_PriorAgnosticAgg_binRegret_kong08_known_marginal_ge
-- name    : PriorAgnosticAgg.binRegret_kong08_known_marginal_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:59:31.242692+00:00
-- url     : https://prove2.me/theorems/aed1b627-bfec-5f77-8a85-fbae934e9d78
-- title:
--   Kong et al. aggregator ($\hat\lambda=0.8$) with the true prior mean has regret at least $0.0388$ (Table 6)
-- statement:
--   In the known-marginal setting the prior mean $\mu$ is identified, and the Kong et al. (2024) aggregator of equation (7) is evaluated with $\hat\mu=\mu$ and $\hat\lambda=0.8$:
--   $$f(x_1,x_2)=\frac{(1-\mu)^{2\hat\lambda-1}x_1x_2}{(1-\mu)^{2\hat\lambda-1}x_1x_2+\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)} .$$
--
--   Consider $\Theta=\{\tfrac3{10},1\}$ with prior $\Pr[\theta=1]=\lambda=\tfrac9{20}$, so that
--   $$\mu=(1-\lambda)\theta_1+\lambda\theta_2=\tfrac{123}{200}.$$
--   Each expert receives a conditionally independent binary signal with $\Pr[s_i=1\mid\theta_1]=\tfrac3{25}$ and $\Pr[s_i=1\mid\theta_2]=1$. On this structure
--   $$L(f\mid\Theta,\pi)\ \ge\ 0.0388 .$$
--
--   Hence the worst-case regret of this baseline in the known-marginal setting is at least $0.0388$. This is consistent with the value $0.0389$ in Table 6; numerical maximization gives about $0.038882$. It is far above the $0.022763$ of $f_{0.656089,0.498268}$ (Proposition 5.3).
-- source:
--   arXiv:2604.24517v2, Section 5.1 and Table 6, p. 23 (Kong et al. (2024) with lambda = 0.8 and the true prior mean, listed worst-case regret 0.0389); eq. (7), p. 13

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_kong08_known_marginal_ge :
    let θ₁ : ℝ := 3/10
    let θ₂ : ℝ := 1
    let lam : ℝ := 9/20
    let μ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    (388 : ℝ) / 10000 ≤ binRegret (fun x₁ x₂ =>
        (1 - μ) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      θ₁ θ₂ lam (3/25) 1 (3/25) 1 := by sorry
end PriorAgnosticAgg
