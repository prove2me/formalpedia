-- Prove2me | Theorems.hex_5d.hex_6e.Thm_PriorAgnosticAgg_RegGen_antiextremized_pool_low
-- name    : PriorAgnosticAgg.RegGen_antiextremized_pool_low
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:09:43.855309+00:00
-- url     : https://prove2.me/theorems/5d6e5e78-d5cc-538c-999d-99fdda9fb9d7
-- title:
--   Shrunk pool $A^k/(A^k+(1-A)^k)$ is minimax for $k\in[2/5,3/5]$
-- statement:
--   **Stronger shrinkage of the average is still minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $k>0$ let $A=\tfrac{x_1+x_2}2$ and
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},$$
--   which multiplies the log-odds of the average forecast by $k$. For every $k\in[\tfrac25,\tfrac35]$,
--   $$R_{\mathrm{Gen}}(t_k)=\tfrac14 .$$
--
--   This extends the minimax window of log-odds rescalings of the average to $k\in[\tfrac25,\tfrac85]\cup\{2\}$, using the companion results for $[\tfrac35,1]$, $[1,\tfrac85]$ and $k=2$. Shrinking the log-odds of the average by any factor between $\tfrac25$ and $1$ keeps exact prior-agnostic optimality.
--
--   **Formalization Note** The exponent is a real number and the powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_antiextremized_pool_low :
    ∀ k : ℝ, 2/5 ≤ k → k ≤ 3/5 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
