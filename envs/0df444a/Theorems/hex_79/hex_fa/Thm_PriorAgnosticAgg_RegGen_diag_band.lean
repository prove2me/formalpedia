-- Prove2me | Theorems.hex_79.hex_fa.Thm_PriorAgnosticAgg_RegGen_diag_band
-- name    : PriorAgnosticAgg.RegGen_diag_band
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:34:58.444373+00:00
-- url     : https://prove2.me/theorems/79fa6224-9c0c-5436-8f97-457c65f575bb
-- title:
--   General-minimax aggregators satisfy $|f(x,x)-x|\le|x-\tfrac12|$
-- statement:
--   **Diagonal band for general-minimax aggregators.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregator $f:[0,1]^2\to\mathbb R$ over all binary-state information structures with two conditionally arbitrary experts (Section 4.2). The minimax value of this problem is $\tfrac14$ (Corollary 4.2).
--
--   If $R_{\mathrm{Gen}}(f)\le\tfrac14$, then for every $x\in(0,1)$ the value of $f$ on the diagonal is constrained:
--   $$\min\Bigl(\tfrac12,\;2x-\tfrac12\Bigr)\;\le\;f(x,x)\;\le\;\max\Bigl(\tfrac12,\;2x-\tfrac12\Bigr).$$
--   Equivalently, $|f(x,x)-x|\le|x-\tfrac12|$: when both experts report the same forecast $x$, a minimax-optimal aggregator outputs a value within distance $|x-\tfrac12|$ of $x$; in particular it lies on the same side of $\tfrac12$ as $x$ (weakly) and never exceeds $2x-\tfrac12$ in the direction away from $\tfrac12$.
--
--   This necessary condition explains why the constant rule $\tfrac12$ and naive Bayes ($f(x,x)$ moving away from $\tfrac12$ only moderately) can be minimax on general structures, while aggregators that extrapolate the common forecast too aggressively (such as $f_\alpha$ with $\alpha>1$) cannot.
--
--   **Formalization Note** `RegGen f` takes values in `EReal`; the hypothesis is stated as `RegGen f ≤ ((1/4 : ℝ) : EReal)`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 (general information structures) and Corollary 4.2 (minimax value 1/4); consequence of the diagonal hard instance used for the lower bound

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_diag_band (f : ℝ → ℝ → ℝ) (h : RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal)) (x : ℝ)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) : min (1 / 2) (2 * x - 1 / 2) ≤ f x x ∧ f x x ≤ max (1 / 2) (2 * x - 1 / 2) := by sorry
end PriorAgnosticAgg
