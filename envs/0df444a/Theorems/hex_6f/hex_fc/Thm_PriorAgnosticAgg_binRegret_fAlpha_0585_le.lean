-- Prove2me | Theorems.hex_6f.hex_fc.Thm_PriorAgnosticAgg_binRegret_fAlpha_0585_le
-- name    : PriorAgnosticAgg.binRegret_fAlpha_0585_le
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T07:10:15.998779+00:00
-- url     : https://prove2.me/theorems/6ffc48a0-2536-5f16-82a4-9afc89b4d85f
-- title:
--   Seven-variable regret bound for $f_{0.585}$
-- statement:
--   Let $f_{0.585}$ be the log-odds aggregator with $\alpha=0.585$:
--   $$f_{0.585}(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{0.585}\left(\frac{1-x_2}{x_2}\right)^{0.585}},$$
--   extended to the boundary of $[0,1]^2$ by the log-odds convention. For every state space $0\le\theta_1\le\theta_2\le1$, every prior $\lambda=\Pr[\theta=\theta_2]\in[0,1]$, and all binary-signal probabilities $u_i=\Pr[s_i=1\mid\theta_1]$ and $v_i=\Pr[s_i=1\mid\theta_2]$ in $[0,1]$ ($i=1,2$), the regret of $f_{0.585}$ on the conditionally independent binary-signal structure satisfies
--   $$\mathrm{binRegret}(f_{0.585};\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)\le 0.025512 .$$
--
--   This is the seven-variable optimization in the proof of Theorem 3.2. The source solves it numerically and reports the maximum $\approx0.02551172$, attained at $\theta_1\approx0.21097$, $\theta_2=1$, prior mean $\mu\approx0.65866$, with reports $x^\dagger\approx0.21097$ and $x^\ddagger\approx0.87002$ for both experts. Together with the reduction to binary signals, it gives Theorem 3.2.
-- source:
--   Chen, Peng, Tang, arXiv:2604.24517v2, proof of Theorem 3.2, p. 12 (seven-variable program and the reported optimum 0.025512, Figure 1)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

/-- The seven-variable bound behind Theorem 3.2 (arXiv:2604.24517v2, p. 12): for every state space
`0 ≤ θ₁ ≤ θ₂ ≤ 1`, every prior `λ ∈ [0,1]` and all binary-signal probabilities `u_i, v_i ∈ [0,1]`,
the regret of `f_{0.585}` on the conditionally independent binary-signal structure is at most
`0.025512`. -/
theorem binRegret_fAlpha_0585_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (h₀ : 0 ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂)
    (h₁ : θ₂ ≤ 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlpha 0.585) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 0.025512 := by sorry

end PriorAgnosticAgg
