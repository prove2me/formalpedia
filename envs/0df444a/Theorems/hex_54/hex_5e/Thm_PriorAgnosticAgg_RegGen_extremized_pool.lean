-- Prove2me | Theorems.hex_54.hex_5e.Thm_PriorAgnosticAgg_RegGen_extremized_pool
-- name    : PriorAgnosticAgg.RegGen_extremized_pool
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:38:22.600832+00:00
-- url     : https://prove2.me/theorems/545eef45-7bdb-570b-9453-81dc6698b266
-- title:
--   Extremized linear pool $A^k/(A^k+(1-A)^k)$ is minimax for $k\in[1,8/5]$, not for $k\ge3$
-- statement:
--   **Extremized linear pools.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   For an exponent $k>0$, the *extremized linear pool* first averages the two forecasts, $A=\tfrac{x_1+x_2}2$, and then pushes the average away from $\tfrac12$:
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k}.$$
--   For $k=1$ this is the simple average. For $k>1$ it is the standard extremization used in forecasting practice; equivalently, it multiplies the log-odds of $A$ by $k$. The theorem states:
--
--   1. for every $k\in[1,\tfrac85]$, $R_{\mathrm{Gen}}(t_k)=\tfrac14$, so moderate extremization is exactly minimax;
--   2. for every $k\ge3$, $R_{\mathrm{Gen}}(t_k)>\tfrac14$.
--
--   So moderate extremization costs nothing in prior-agnostic robustness, while strong extremization does. The diagonal condition shows the exact cut-off is $k\le2$: near $x_1=x_2=\tfrac12$, the slope $k$ must satisfy $(k-1)^2\le1$.
--
--   **Formalization Note** The exponent is a real number and the powers are `Real.rpow`. The aggregator is written inline as a function of $(x_1,x_2)$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_extremized_pool :
    (∀ k : ℝ, 1 ≤ k → k ≤ 8/5 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ k : ℝ, 3 ≤ k →
      ((1 / 4 : ℝ) : EReal) <
        RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))) := by sorry
end PriorAgnosticAgg
