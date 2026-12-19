-- Prove2me | Theorems.hex_95.hex_01.Thm_PriorAgnosticAgg_RegGen_fAlpha_eq_quarter_iff
-- name    : PriorAgnosticAgg.RegGen_fAlpha_eq_quarter_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:34:33.860584+00:00
-- url     : https://prove2.me/theorems/9501fe7b-8740-534c-85ec-0a993cf41594
-- title:
--   $R_{\mathrm{Gen}}(f_\alpha)=1/4\iff\alpha\le1$
-- statement:
--   **Exactly which log-odds aggregators are minimax-optimal on general information structures.** For $\alpha\ge0$ let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit}f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. Let $R_{\mathrm{Gen}}(f)$ be its worst-case expected squared regret over all binary-state information structures, with no independence assumption (Section 4.2). Then
--   $$R_{\mathrm{Gen}}(f_\alpha)=\frac14\iff\alpha\le1 .$$
--
--   Since $\tfrac14$ is the minimax value over general structures (Corollary 4.2), the log-odds family is minimax-optimal on general structures exactly for $0\le\alpha\le1$. This ranges from the trivial forecast $f_0\equiv\tfrac12$ through averaging-like $\alpha=\tfrac12$ to naive Bayes $\alpha=1$; every extrapolating aggregator $\alpha>1$ is strictly suboptimal. The paper exhibits the trivial forecast as an optimal aggregator on general structures; this result shows that optimality on general structures does not force giving up extrapolation, up to $\alpha=1$.
--
--   **Formalization Note** `RegGen f` is valued in `EReal`; `fAlpha α` uses the real power `((1-x)/x)^α`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation function f_alpha), Section 4.2 and Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1 (regret = E[(f - p12)^2]); Section 4.2 discussion of the trivial forecast as optimal on general structures

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_eq_quarter_iff (α : ℝ) (hα : 0 ≤ α) :
    RegGen.{u} (fAlpha α) = ((1 / 4 : ℝ) : EReal) ↔ α ≤ 1 := by sorry
end PriorAgnosticAgg
