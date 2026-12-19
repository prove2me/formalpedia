-- Prove2me | Theorems.hex_4f.hex_43.Thm_PriorAgnosticAgg_RegGen_fAlphaBeta_diag_iff
-- name    : PriorAgnosticAgg.RegGen_fAlphaBeta_diag_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:22:55.562541+00:00
-- url     : https://prove2.me/theorems/4f43e3e5-0338-5d13-8991-a2e7060731a9
-- title:
--   Equal-weight log-odds pooling is minimax iff $\alpha\le 1$
-- statement:
--   **Equal-weight log-odds pooling: minimax iff the total weight is at most 2.** For weights $\alpha,\beta\ge0$ the weighted log-odds aggregator $f_{\alpha,\beta}$ is defined on reports $x_1,x_2\in(0,1)$ by
--   $$\operatorname{logit} f_{\alpha,\beta}(x_1,x_2)=\alpha\operatorname{logit}x_1+\beta\operatorname{logit}x_2 ,$$
--   with the boundary convention of Definition 3.1. With equal weights it is the paper's log-odds aggregator: $f_{\alpha,\alpha}=f_\alpha$.
--
--   For every $\alpha\ge0$,
--   $$R_{\mathrm{Gen}}(f_{\alpha,\alpha})=\tfrac14\iff\alpha\le1 .$$
--   Here $R_{\mathrm{Gen}}$ is the worst-case expected squared regret over all binary-state information structures, whose minimax value is $\tfrac14$.
--
--   This is the diagonal $\alpha=\beta$ of the conjectured region $\{\alpha+\beta\le2\}$ on which weighted log-odds pooling is minimax. Together with the triangle $\alpha+\beta\le1$, the axes $\beta=0$ and $\alpha=0$ (each up to weight $2$), and the strict failure for $\alpha+\beta>2$, it determines the region's boundary at $(1,1)$, $(2,0)$ and $(0,2)$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8, log-odds aggregator f_alpha), Section 3 (two-expert model with binary state) and Corollary 4.2 (p. 18, minimax value 1/4)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_99.hex_c5.Def_PriorAgnosticAgg_fAlphaBeta
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlphaBeta_diag_iff (α : ℝ) (hα : 0 ≤ α) :
    RegGen.{u} (fAlphaBeta α α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1 := by sorry
end PriorAgnosticAgg
