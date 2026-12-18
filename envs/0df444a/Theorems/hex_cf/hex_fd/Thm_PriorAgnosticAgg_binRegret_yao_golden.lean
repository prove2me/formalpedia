-- Prove2me | Theorems.hex_cf.hex_fd.Thm_PriorAgnosticAgg_binRegret_yao_golden
-- name    : PriorAgnosticAgg.binRegret_yao_golden
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:04:45.389244+00:00
-- url     : https://prove2.me/theorems/cffdba22-21ba-5594-af13-615b53f246c3
-- title:
--   Averaged adversary of Theorem 5.1: mean regret $\ge (5\sqrt5-11)/8$
-- statement:
--   **The averaged adversary of Theorem 5.1.**
--
--   Consider the two binary-signal structures of Table 5. In both, the experts' signals $s\in\{s_L,s_H\}$ are conditionally independent and identically distributed.
--   1. $\pi_A$: the states are $\Theta_A=\{\tfrac{3-\sqrt5}{4},\,1\}$, with prior $\Pr[\theta=1]=\tfrac{3-\sqrt5}{2}$. The signal probabilities are $\Pr[s_H\mid\tfrac{3-\sqrt5}{4}]=\tfrac{3-\sqrt5}{4}$ and $\Pr[s_H\mid 1]=1$.
--   2. $\pi_B$: the states are $\Theta_B=\{0,\,\tfrac{1+\sqrt5}{4}\}$, with prior $\Pr[\theta=\tfrac{1+\sqrt5}{4}]=\tfrac{\sqrt5-1}{2}$. The signal probabilities are $\Pr[s_H\mid 0]=0$ and $\Pr[s_H\mid\tfrac{1+\sqrt5}{4}]=\tfrac{1+\sqrt5}{4}$.
--
--   In both structures each signal has marginal probability $\tfrac12$, and the expert reports $\tfrac{3-\sqrt5}{4}$ or $\tfrac{1+\sqrt5}{4}$. So the experts' marginal forecast distributions are identical. For every aggregation function $f$,
--   $$\frac12\Big(L(f\mid\Theta_A,\pi_A\circ\pi_A)+L(f\mid\Theta_B,\pi_B\circ\pi_B)\Big)\ \ge\ \frac{5\sqrt5-11}{8}\approx 0.0225425 .$$
--
--   This is the computation in the proof of Theorem 5.1. The best response to the uniform mixture attains exactly $\tfrac{5\sqrt5-11}{8}$. Since the two structures have the same marginals, knowing the marginal forecast distributions does not help the aggregator.
--
--   **Formalization Note** Each regret is the platform function `binRegret`, with $u_i=\Pr[s_H\mid\theta_1]$ and $v_i=\Pr[s_H\mid\theta_2]$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 5.1 and Table 5, pp. 20-22

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_yao_golden (f : ℝ → ℝ → ℝ) :
    (5 * Real.sqrt 5 - 11) / 8 ≤
      (binRegret f ((3 - Real.sqrt 5) / 4) 1 ((3 - Real.sqrt 5) / 2) ((3 - Real.sqrt 5) / 4) 1
          ((3 - Real.sqrt 5) / 4) 1 +
        binRegret f 0 ((1 + Real.sqrt 5) / 4) ((Real.sqrt 5 - 1) / 2) 0 ((1 + Real.sqrt 5) / 4)
          0 ((1 + Real.sqrt 5) / 4)) / 2 := by sorry
end PriorAgnosticAgg
