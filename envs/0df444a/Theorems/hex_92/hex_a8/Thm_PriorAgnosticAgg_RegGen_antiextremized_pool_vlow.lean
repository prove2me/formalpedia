-- Prove2me | Theorems.hex_92.hex_a8.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool_vlow
-- name    : PriorAgnosticAgg.RegGen_antiextremized_pool_vlow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:11:15.295014+00:00
-- url     : https://prove2.me/theorems/92a8a679-6fcc-5e69-b2e3-c245d583c713
-- title:
--   Shrunk pool $A^k/(A^k+(1-A)^k)$ is minimax for $k\in[1/5,2/5]$
-- statement:
--   **Strong shrinkage of the average is still minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $k>0$ let $A=\tfrac{x_1+x_2}2$ and
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},$$
--   which multiplies the log-odds of the average forecast by $k$. For every $k\in[\tfrac15,\tfrac25]$,
--   $$R_{\mathrm{Gen}}(t_k)=\tfrac14 .$$
--
--   Together with the companion results, which cover $[\tfrac25,2]$, the pool $t_k$ is minimax for every $k\in[\tfrac15,2]$ and for no $k>2$. Even shrinking the log-odds of the average to a fifth keeps exact prior-agnostic optimality.
--
--   **Formalization Note** The exponent is a real number and the powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_antiextremized_pool_vlow :
    ∀ k : ℝ, 1/5 ≤ k → k ≤ 2/5 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
