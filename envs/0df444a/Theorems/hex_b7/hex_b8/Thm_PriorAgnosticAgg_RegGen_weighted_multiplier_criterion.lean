-- Prove2me | Theorems.hex_b7.hex_b8.Thm_PriorAgnosticAgg_RegGen_weighted_multiplier_criterion
-- name    : PriorAgnosticAgg.RegGen_weighted_multiplier_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:48:19.883337+00:00
-- url     : https://prove2.me/theorems/b7b80331-1b99-5d3e-aee4-1a7e789c752d
-- title:
--   Weight-free multiplier criterion for weighted-average profiles
-- statement:
--   **A weight-free multiplier criterion for profiles of a weighted average.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   Fix a weight $w\in[0,1]$. Let $h:\mathbb R\to\mathbb R$ be measurable, and let $m:\mathbb R\to\mathbb R$ be measurable with $|m|\le C$ on $[0,1]$. Suppose that:
--
--   1. $0\le h(x)\le1$ for $x\in[0,1]$;
--   2. the functions $x\mapsto -x\,m(x)$ and $x\mapsto(1-x)\,m(x)$ are convex on $[0,1]$;
--   3. for every $x\in[0,1]$,
--   $$h(x)^2\le\tfrac14-2x\,m(x),\qquad\bigl(1-h(x)\bigr)^2\le\tfrac14+2(1-x)\,m(x).$$
--
--   Then
--   $$R_{\mathrm{Gen}}\Bigl(h\bigl(wx_1+(1-w)x_2\bigr)\Bigr)=\tfrac14 .$$
--
--   The function $m$ is a one-variable dual multiplier. Conditions 2 and 3 do not involve $w$, so one multiplier certifies the profile $h$ under every weighting of the experts. The choice $m=\tfrac12-h$ gives the convexity criterion. Linear multipliers $m(x)=-c(x-\tfrac12)$ with $c\ge0$ give the quadratic band test.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_multiplier_criterion (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h m : ℝ → ℝ) (C : ℝ) (hm : Measurable h) (hmm : Measurable m)
    (hC : ∀ x ∈ Set.Icc (0:ℝ) 1, |m x| ≤ C)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ 1)
    (hG : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => -(x * m x)))
    (hH : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * m x))
    (hd0 : ∀ x ∈ Set.Icc (0:ℝ) 1, h x ^ 2 ≤ 1 / 4 - 2 * x * m x)
    (hd1 : ∀ x ∈ Set.Icc (0:ℝ) 1, (1 - h x) ^ 2 ≤ 1 / 4 + 2 * (1 - x) * m x) :
    RegGen.{u} (fun x₁ x₂ => h (w * x₁ + (1 - w) * x₂)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
