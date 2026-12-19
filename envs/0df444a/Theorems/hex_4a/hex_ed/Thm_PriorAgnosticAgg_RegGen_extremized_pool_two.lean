-- Prove2me | Theorems.hex_4a.hex_ed.Thm_PriorAgnosticAgg_RegGen_extremized_pool_two
-- name    : PriorAgnosticAgg.RegGen_extremized_pool_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:49:10.017663+00:00
-- url     : https://prove2.me/theorems/4aed1b3e-169f-5ca5-8a75-6050da156c9d
-- title:
--   Doubling the log-odds of the average, $A^2/(A^2+(1-A)^2)$, is minimax
-- statement:
--   **The boundary extremization exponent $k=2$.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). With $A=\tfrac{x_1+x_2}2$, the aggregator
--   $$t_2(x_1,x_2)=\frac{A^2}{A^2+(1-A)^2},$$
--   which doubles the log-odds of the average forecast, satisfies
--   $$R_{\mathrm{Gen}}(t_2)=\tfrac14 .$$
--
--   The exponent $k=2$ is extremal. For the pool $t_k=A^k/(A^k+(1-A)^k)$, the diagonal lower bound $R_{\mathrm{Gen}}(f)\ge(f(x,x)-x)^2+x(1-x)$ forces $(k-1)^2\le1$, since $t_k$ has slope $k$ at $x_1=x_2=\tfrac12$. So no $k>2$ is minimax. At $k=2$ this test is tight to second order, yet $t_2$ is still exactly minimax. Doubling the log-odds is therefore the strongest extremization of the average that keeps prior-agnostic optimality.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; extremized linear pool as in Baron, Mellers, Tetlock, Stone, Ungar (2014), Two reasons to make aggregated probability forecasts more extreme, Decision Analysis 11(2)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_extremized_pool_two :
    RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ 2 / (((x₁ + x₂) / 2) ^ 2 + (1 - (x₁ + x₂) / 2) ^ 2))
      = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
