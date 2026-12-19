-- Prove2me | Theorems.hex_ca.hex_d8.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_single_iff
-- name    : PriorAgnosticAgg.RegGen_fAlphaBeta_single_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:01:17.72447+00:00
-- url     : https://prove2.me/theorems/cad85071-289c-5c84-b78f-ae6a1af04613
-- title:
--   Log-odds pooling that follows one expert is minimax iff its exponent is $\le2$
-- statement:
--   **Log-odds pooling that follows one expert.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). The weighted log-odds aggregator $f_{\alpha,\beta}$ is defined by $\operatorname{logit}f_{\alpha,\beta}(x_1,x_2)=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2$, with the boundary convention of Definition 3.1.
--
--   For every $\alpha\ge0$,
--   $$R_{\mathrm{Gen}}(f_{\alpha,0})=\tfrac14\iff\alpha\le2,\qquad R_{\mathrm{Gen}}(f_{0,\alpha})=\tfrac14\iff\alpha\le2 .$$
--
--   Here $f_{\alpha,0}(x_1,x_2)=x_1^\alpha/(x_1^\alpha+(1-x_1)^\alpha)$ in the interior: the aggregate extremizes (or, for $\alpha<1$, shrinks) a single expert's forecast and ignores the other. Together with the minimaxity for $\alpha+\beta\le1$ and the failure for $\alpha+\beta>2$, this supports the conjecture that $f_{\alpha,\beta}$ with $\alpha,\beta\ge0$ is minimax exactly when $\alpha+\beta\le2$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`). The boundary convention sets $f_{\alpha,0}=0$ when the ignored report is $0$ and $f_{\alpha,0}=1$ when it is $1$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8) and Section 4.2, Corollary 4.2 (p. 18-19): log-odds aggregation, general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlphaBeta_single_iff (α : ℝ) (a0 : 0 ≤ α) :
    (RegGen.{u} (fAlphaBeta α 0) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) ∧
    (RegGen.{u} (fAlphaBeta 0 α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 2) := by sorry
end PriorAgnosticAgg
