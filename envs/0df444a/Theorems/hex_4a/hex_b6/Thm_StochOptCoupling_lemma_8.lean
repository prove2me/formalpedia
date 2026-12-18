-- Prove2me | Theorems.hex_4a.hex_b6.Thm_StochOptCoupling_lemma_8
-- name    : StochOptCoupling.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:15.110868+00:00
-- url     : https://prove2.me/theorems/4ab60e43-ff72-5724-9801-6f70b0332c63
-- title:
--   Lemma 8 — a bounded lsc f(x, y) convex in x is an increasing pointwise limit of continuous functions convex in x
-- statement:
--   Let $X$ be a compact convex metrizable subset of a locally convex Hausdorff topological vector space, and $Y$ a metric space. Let $f:X\times Y\to\mathbb R$ be bounded and lower semicontinuous, with $x\mapsto f(x,y)$ convex for every $y\in Y$. Then there are continuous $f_n:X\times Y\to\mathbb R$ such that (i) $f_n\le f_{n+1}\le f$ for all $n$; (ii) $f_n\uparrow f$ pointwise on $X\times Y$; (iii) for every $y\in Y$ and $n$, $x\mapsto f_n(x,y)$ is convex.
--
--   Differences from the source:
--   - encoding: functions on X × Y with X ⊆ E → functions on E × Y whose continuity, lower semicontinuity, boundedness, monotonicity, convergence and convexity are required on X × Y only; reason: values off X × Y play no role
--   - encoding: X metrizable → the instance binder [TopologicalSpace.MetrizableSpace X] on the subspace X; reason: same condition
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 8, p. 60 (PDF 60)

import Mathlib

open Filter Topology

namespace StochOptCoupling

/-- **Lemma 8** (arXiv:2603.11448v1, Lemma 8, p. 60). Let `X` be a compact convex metrizable subset of
a locally convex Hausdorff topological vector space `E` and `Y` a metric space. Let `f : X × Y → ℝ` be
bounded and lower semicontinuous with `x ↦ f(x, y)` convex for every `y`. Then there are continuous
`f_n : X × Y → ℝ` with (i) `f_n ≤ f_{n+1} ≤ f`, (ii) `f_n ↑ f` pointwise on `X × Y`, and (iii)
`x ↦ f_n(x, y)` convex for every `y` and `n`. (Functions on `X × Y` are functions on `E × Y`
restricted to `X × Y`.) -/
theorem lemma_8 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {Y : Type*} [MetricSpace Y] (K : Set E) (hKc : IsCompact K) (hKconv : Convex ℝ K)
    [TopologicalSpace.MetrizableSpace K] (f : E × Y → ℝ)
    (hf_lsc : LowerSemicontinuousOn f (K ×ˢ Set.univ))
    (hf_bdd : ∃ B : ℝ, ∀ p ∈ K ×ˢ (Set.univ : Set Y), |f p| ≤ B)
    (hf_conv : ∀ y : Y, ConvexOn ℝ K (fun x => f (x, y))) :
    ∃ fn : ℕ → E × Y → ℝ, (∀ n, ContinuousOn (fn n) (K ×ˢ Set.univ)) ∧
      (∀ n, ∀ p ∈ K ×ˢ (Set.univ : Set Y), fn n p ≤ fn (n + 1) p ∧ fn (n + 1) p ≤ f p) ∧
      (∀ p ∈ K ×ˢ (Set.univ : Set Y), Tendsto (fun n => fn n p) atTop (𝓝 (f p))) ∧
      ∀ n (y : Y), ConvexOn ℝ K (fun x => fn n (x, y)) := by sorry

end StochOptCoupling
