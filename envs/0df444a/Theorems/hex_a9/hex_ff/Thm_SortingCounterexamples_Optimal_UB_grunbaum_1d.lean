-- Prove2me | Theorems.hex_a9.hex_ff.Thm_SortingCounterexamples_Optimal_UB_grunbaum_1d
-- name    : SortingCounterexamples.Optimal.UB.grunbaum_1d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:05.366379+00:00
-- url     : https://prove2.me/theorems/a9ffc2ad-74a3-47c1-8b03-f07cddfe94e0
-- title:
--   One-dimensional Grünbaum inequality for log-concave survival functions
-- statement:
--   Let $\nu$ be a probability measure on $\mathbb R$ with finite first moment and mean $m=\int x\,d\nu(x)$. Suppose that its survival function
--   $$S(t)=\nu([t,\infty))$$
--   is log-concave on $\mathbb R$, in the sense that $S(\lambda x+(1-\lambda)y)\ge S(x)^{\lambda}S(y)^{1-\lambda}$ for all $x,y\in\mathbb R$ and $\lambda\in[0,1]$. Then
--   $$\nu([m,\infty))\ \ge\ \frac1e .$$
--
--   This is the one-dimensional core of Grünbaum's inequality for log-concave densities (Theorem 4.1 of the source): the survival function of every one-dimensional marginal of a log-concave density is log-concave by the Prékopa–Leindler inequality, so the halfspace bound reduces to this statement.
--
--   **Formalization Note** Log-concavity is the platform predicate `ConvexOptimization.LogConcaveOn` (power form, zeros allowed) applied to $t\mapsto \nu([t,\infty))$ as a real number.
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Theorem 4.1 (one-dimensional case; cf. Lovász–Vempala 2007, Lemma 5.12)

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn

open MeasureTheory

namespace SortingCounterexamples.Optimal

/-- One-dimensional Grünbaum inequality: if the survival function `t ↦ ν [t, ∞)` of a
probability measure `ν` on `ℝ` with finite mean is log-concave, then `ν [mean, ∞) ≥ 1/e`. -/
theorem UB.grunbaum_1d (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun x : ℝ => x) ν)
    (hlc : ConvexOptimization.LogConcaveOn Set.univ (fun t : ℝ => (ν (Set.Ici t)).toReal)) :
    ENNReal.ofReal (Real.exp (-1)) ≤ ν (Set.Ici (∫ x, x ∂ν)) := by sorry

end SortingCounterexamples.Optimal
