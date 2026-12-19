-- Prove2me | Theorems.hex_bd.hex_73.Thm_PriorAgnosticAgg_RegGen_weighted_profile_convex
-- name    : PriorAgnosticAgg.RegGen_weighted_profile_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:39:40.251261+00:00
-- url     : https://prove2.me/theorems/bd732bd4-c2b7-54c2-a726-eebb227c91d4
-- title:
--   Convexity criterion for profiles of a weighted average
-- statement:
--   **A convexity criterion for profiles of a weighted average.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with two experts (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Every minimax $f$ satisfies the diagonal band $\bigl(f(x,x)-x\bigr)^2\le\bigl(x-\tfrac12\bigr)^2$ on $(0,1)$.
--
--   Fix a weight $w\in[0,1]$ and let $h:\mathbb R\to\mathbb R$ be measurable. Suppose that on $[0,1]$:
--
--   1. $0\le h(x)\le1$;
--   2. $h$ satisfies the band $\bigl(h(x)-x\bigr)^2\le\bigl(x-\tfrac12\bigr)^2$;
--   3. both $x\mapsto x\,h(x)$ and $x\mapsto(1-x)\bigl(1-h(x)\bigr)$ are convex on $[0,1]$.
--
--   Then the aggregator that applies $h$ to the weighted average of the two reports is minimax:
--   $$R_{\mathrm{Gen}}\Bigl(h\bigl(w x_1+(1-w)x_2\bigr)\Bigr)=\tfrac14 .$$
--
--   The conditions do not involve the weight, so a single profile $h$ is robust under every way of weighting the two experts. The case $w=\tfrac12$ is the criterion for profiles of the simple average.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_weighted_profile_convex (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h : ℝ → ℝ)
    (hm : Measurable h)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ 1)
    (hband : ∀ x ∈ Set.Icc (0:ℝ) 1, (h x - x) ^ 2 ≤ (x - 1 / 2) ^ 2)
    (hc0 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => x * h x))
    (hc1 : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * (1 - h x))) :
    RegGen.{u} (fun x₁ x₂ => h (w * x₁ + (1 - w) * x₂)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
