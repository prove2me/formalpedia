-- Prove2me | Theorems.hex_7d.hex_87.Thm_PriorAgnosticAgg_binRegret_fAlpha_05168_known_le
-- name    : PriorAgnosticAgg.binRegret_fAlpha_05168_known_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:10:15.955257+00:00
-- url     : https://prove2.me/theorems/7d878cec-0451-5159-be11-5f5d57452bb5
-- title:
--   Binary-signal regret bound for $f_{0.5168}$ with known states $\{0,1\}$
-- statement:
--   Let $f_{0.5168}$ be the log-odds aggregator with $\alpha=0.5168$:
--   $$f_{0.5168}(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{0.5168}\left(\frac{1-x_2}{x_2}\right)^{0.5168}}.$$
--   Take the state space known to be $\{0,1\}$, i.e. $\theta_1=0$ and $\theta_2=1$. For every prior $\lambda=\Pr[\theta=1]\in[0,1]$ and all binary-signal probabilities $u_i=\Pr[s_i=1\mid\theta=0]$ and $v_i=\Pr[s_i=1\mid\theta=1]$ in $[0,1]$, the regret of $f_{0.5168}$ on the conditionally independent binary-signal structure satisfies
--   $$\mathrm{binRegret}(f_{0.5168};0,1,\lambda,u_1,v_1,u_2,v_2)\le 0.022599 .$$
--
--   This is the finite-dimensional bound behind Proposition 3.5. The source reports the numerical maximum $\approx0.0225986$, attained at prior mean $\mu\approx0.81293$ with expert 1 reporting $\approx0.20043$ or $\approx0.99783$ and expert 2 uninformative. Together with the reduction to binary signals, it gives Proposition 3.5.
-- source:
--   Chen, Peng, Tang, arXiv:2604.24517v2, Proposition 3.5 and its numerical discussion, p. 15 (Figure 2)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

/-- The bound behind Proposition 3.5 (arXiv:2604.24517v2, p. 15): with the state space known to be
`{0, 1}`, for every prior `λ ∈ [0,1]` and all binary-signal probabilities `u_i, v_i ∈ [0,1]`, the
regret of `f_{0.5168}` on the conditionally independent binary-signal structure is at most
`0.022599`. -/
theorem binRegret_fAlpha_05168_known_le (lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlpha 0.5168) 0 1 lam u₁ v₁ u₂ v₂ ≤ 0.022599 := by sorry

end PriorAgnosticAgg
