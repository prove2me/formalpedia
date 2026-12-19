-- Prove2me | Theorems.hex_c5.hex_b3.Thm_PriorAgnosticAgg_RegGen_extremized_pool_strong
-- name    : PriorAgnosticAgg.RegGen_extremized_pool_strong
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:09:43.710275+00:00
-- url     : https://prove2.me/theorems/c5b31cd1-3e30-5a1e-82ec-aabfdd2ede83
-- title:
--   Extremized pool $A^k/(A^k+(1-A)^k)$ is minimax for $k\in[8/5,2]$
-- statement:
--   **Strong extremization of the average, up to the threshold.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $k>0$ let $A=\tfrac{x_1+x_2}2$ and
--   $$t_k(x_1,x_2)=\frac{A^k}{A^k+(1-A)^k},$$
--   which multiplies the log-odds of the average forecast by $k$. For every $k\in[\tfrac85,2]$,
--   $$R_{\mathrm{Gen}}(t_k)=\tfrac14 .$$
--
--   This closes the gap between the earlier window $[1,\tfrac85]$ and the boundary exponent $k=2$. Since no $k>2$ is minimax, every extremization of the average by a factor $k\in[1,2]$ is exactly minimax, and $2$ is the threshold.
--
--   **Formalization Note** The exponent is a real number and the powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_extremized_pool_strong :
    ∀ k : ℝ, 8/5 ≤ k → k ≤ 2 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
