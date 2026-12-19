-- Prove2me | Theorems.hex_82.hex_b6.Thm_PriorAgnosticAgg_RegGen_weighted_linear_extremization_iff
-- name    : PriorAgnosticAgg.RegGen_weighted_linear_extremization_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:10.569482+00:00
-- url     : https://prove2.me/theorems/82b6e1fd-e321-5663-8796-0f05ea30b871
-- title:
--   Clipped linear extremization of a weighted average is minimax iff $s\le2$
-- statement:
--   **Clipped linear extremization of a weighted average.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   For a weight $w\in[0,1]$ and a slope $s\ge0$, consider the aggregator that stretches the weighted average away from $\tfrac12$ by the factor $s$ and clips the result to $[0,1]$:
--   $$f_{w,s}(x_1,x_2)=\min\Bigl(1,\ \max\bigl(0,\ \tfrac12+s\,(wx_1+(1-w)x_2-\tfrac12)\bigr)\Bigr).$$
--   Then for every $w\in[0,1]$ and $s\ge0$,
--   $$R_{\mathrm{Gen}}(f_{w,s})=\tfrac14\iff s\le2 .$$
--
--   The admissible amount of linear extremization is the same for every weighting of the experts, and it agrees with the threshold $k\le2$ for power extremization of the odds.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_linear_extremization_iff :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      (RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (1 / 2 + s * ((w * x₁ + (1 - w) * x₂) - 1 / 2))))
        = ((1 / 4 : ℝ) : EReal) ↔ s ≤ 2) := by sorry
end PriorAgnosticAgg
