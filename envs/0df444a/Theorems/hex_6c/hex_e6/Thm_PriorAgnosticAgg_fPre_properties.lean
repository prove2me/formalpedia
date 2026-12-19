-- Prove2me | Theorems.hex_6c.hex_e6.Thm_PriorAgnosticAgg_fPre_properties
-- name    : PriorAgnosticAgg.fPre_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:37:20.846711+00:00
-- url     : https://prove2.me/theorems/6ce64719-8601-5120-8d53-1f932f05c422
-- title:
--   $f_{pre}$ is an admissible, measurable, symmetric, unanimous aggregator
-- statement:
--   **Basic properties of the precision-weighted average scheme.** Let $\varphi(x)=\frac{1}{x(1-x)}$ be the precision of a forecast $x\in(0,1)$. The scheme $f_{pre}$ of Arieli et al. (2018), used in Corollary 4.1 (p. 17), is defined for $x_1,x_2\in(0,1)$ by
--   $$
--   f_{pre}(x_1,x_2)=\begin{cases}\dfrac{\sqrt{\varphi(x_1)}\,x_1+\sqrt{\varphi(x_2)}\,x_2}{\sqrt{\varphi(x_1)}+\sqrt{\varphi(x_2)}}, & |x_1-x_2|>0.4,\\[2ex] \dfrac{\varphi(x_1)\,x_1+\varphi(x_2)\,x_2}{\varphi(x_1)+\varphi(x_2)}, & |x_1-x_2|\le0.4,\end{cases}
--   $$
--   with the boundary handling $f(0,x)=f(x,0)=0$ for $x<1$, $f(1,x)=f(x,1)=1$ for $x>0$, and $f(0,1)=f(1,0)=\tfrac12$. Then:
--
--   1. $f_{pre}$ maps $[0,1]^2$ into $[0,1]$ (it is an aggregation function);
--   2. $f_{pre}$ is Borel measurable on $\mathbb R^2$;
--   3. $f_{pre}$ is symmetric: $f_{pre}(x,y)=f_{pre}(y,x)$ for all $x,y$;
--   4. $f_{pre}$ is unanimous: $f_{pre}(x,x)=x$ for every $x\in[0,1]$.
--
--   Items 1–2 are the standing hypotheses under which the regret of $f_{pre}$ is defined and Corollary 4.1 applies. Item 3 reflects that the aggregator cannot tell which expert is better informed (p. 18). Item 4 says that when the experts agree, $f_{pre}$ repeats their common forecast, as every weighted average does.
--
--   **Formalization Note** `fPre` and `precision` are the platform definitions; `IsAggFn f` means `f([0,1]²) ⊆ [0,1]`.
-- source:
--   arXiv:2604.24517v2, Corollary 4.1 and the definition of f_pre (pp. 17-18); Arieli, Babichenko, Smorodinsky (2018)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem fPre_properties :
    IsAggFn fPre ∧ Measurable (Function.uncurry fPre) ∧ (∀ x y : ℝ, fPre x y = fPre y x) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, fPre x x = x) := by sorry
end PriorAgnosticAgg
