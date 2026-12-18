-- Prove2me | Theorems.hex_d3.hex_fa.Thm_PriorAgnosticAgg_binRegret_yao_best_response
-- name    : PriorAgnosticAgg.binRegret_yao_best_response
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:04:40.476362+00:00
-- url     : https://prove2.me/theorems/d3fa3d83-7e0e-5d22-b1ea-7612f8e413a3
-- title:
--   The best response $f^*$ to the Theorem 3.4 adversary attains $31/1326$
-- statement:
--   In the proof of Theorem 3.4, the adversary picks one of two conditionally independent binary-signal structures (Table 3) with probability $\tfrac12$ each:
--   1. $\pi_A$ has $\Theta_A=\{0,\tfrac56\}$, uniform prior, $\Pr[s_H\mid0]=0$ and $\Pr[s_H\mid\tfrac56]=\tfrac34$;
--   2. $\pi_B$ has $\Theta_B=\{\tfrac16,1\}$, uniform prior, $\Pr[s_H\mid\tfrac16]=\tfrac14$ and $\Pr[s_H\mid1]=1$.
--
--   In both, the experts' reports are $x_L=\tfrac16$ and $x_H=\tfrac56$. The aggregator's best response to this mixture is
--   $$f^*(x_L,x_L)=\tfrac7{78},\qquad f^*(x_H,x_H)=\tfrac{71}{78},\qquad f^*(x_L,x_H)=f^*(x_H,x_L)=\tfrac12 .$$
--   It attains the expected regret
--   $$\tfrac12 L(f^*\mid\Theta_A,\pi_A\circ\pi_A)+\tfrac12 L(f^*\mid\Theta_B,\pi_B\circ\pi_B)=\frac{31}{1326}.$$
--
--   Together with the inequality that every aggregation function has expected regret at least $\tfrac{31}{1326}$ against this adversary, this shows the infimum in the proof of Theorem 3.4 equals $\tfrac{31}{1326}\approx0.023379$ and is attained by $f^*$.
--
--   **Formalization Note** $f^*$ is specified only on the four report profiles; it is set to $\tfrac12$ elsewhere, which never matters.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.4 and Table 3, pp. 13-14 (f*(xL,xL) = 7/78, f*(xH,xH) = 71/78, f*(xL,xH) = 1/2, regret 31/1326)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_yao_best_response :
    let fstar : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if x₁ = 1/6 ∧ x₂ = 1/6 then 7/78 else if x₁ = 5/6 ∧ x₂ = 5/6 then 71/78 else 1/2
    (binRegret fstar 0 (5/6) (1/2) 0 (3/4) 0 (3/4) +
      binRegret fstar (1/6) 1 (1/2) (1/4) 1 (1/4) 1) / 2 = 31 / 1326 := by sorry
end PriorAgnosticAgg
