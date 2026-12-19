-- Prove2me | Theorems.hex_d9.hex_5f.Thm_PriorAgnosticAgg_binRegret_kong_family_ge
-- name    : PriorAgnosticAgg.binRegret_kong_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:56:41.240153+00:00
-- url     : https://prove2.me/theorems/d95fb5a0-6883-5480-ab4d-04b5bda88942
-- title:
--   One CI instance gives every Kong et al. aggregator regret at least $0.0303$
-- statement:
--   **One unknown-state instance on which every Kong et al. aggregator has regret at least $0.0303$.** For $\hat\lambda\in[0,1]$, Kong et al. (2024) aggregate reports $x_1,x_2$ by Eqn. (7) of the source,
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)},\qquad\hat\mu=\frac{x_1+x_2}{2}.$$
--   Consider the conditionally independent binary-signal structure with state space $\Theta=\{\tfrac14,1\}$, prior $\Pr[\theta=1]=\tfrac7{11}$, and two identical experts whose signal is high with probability $\tfrac14$ in state $\tfrac14$ and with probability $1$ in state $1$. The experts report $\tfrac14$ after a low signal and $\tfrac{29}{32}$ after a high one. Then for every $\hat\lambda\in[0,1]$,
--   $$\mathrm{binRegret}\bigl(f^{\hat\lambda}_{\mathrm{ap}};\ \tfrac14,1,\tfrac7{11},\tfrac14,1,\tfrac14,1\bigr)\ \ge\ \frac{303}{10000}=0.0303 .$$
--
--   The prior proxies at the three report profiles are $\tfrac14$, $\tfrac{37}{64}$ and $\tfrac{29}{32}$, so the aggregate depends on $\hat\lambda$ through the powers $(1/3)^{2\hat\lambda-1}$, $(37/27)^{2\hat\lambda-1}$ and $(29/3)^{2\hat\lambda-1}$. As a function of $\hat\lambda$, the regret on this instance has minimum $\approx0.03037$, attained near $\hat\lambda\approx0.94$.
--
--   **Formalization Note** The aggregator is written inline with exponent `2 * l - 1` for $\hat\lambda=$ `l`, as in the platform's statement for $\hat\lambda=0.8$.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator) and Table 2 (unknown-state-space setting), Section 3.2

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_kong_family_ge (l : ℝ) (hl : l ∈ Set.Icc (0:ℝ) 1) :
    (303/10000:ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      (1/4) 1 (7/11) (1/4) 1 (1/4) 1 := by sorry
end PriorAgnosticAgg
