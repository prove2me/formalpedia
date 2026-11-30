-- Prove2me | Theorems.hex_4e.hex_cf.Thm_SpatialHalfspace_FullLabels_count_hoeffding
-- name    : SpatialHalfspace.FullLabels.count_hoeffding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:01.838142+00:00
-- url     : https://prove2.me/theorems/4ecfa6b1-e989-5df9-bcaa-1883f2fe025d
-- title:
--   Hoeffding bound for the known-mass label estimator
-- statement:
--   This is the local estimation step of Theorem 5.1 (Lemma B.3 of the source), in the setting where the feature marginal is known.
--
--   Let $Q$ be a probability law on $\mathbb R^D\times\{0,1\}$ and let $x\in\mathbb R^D$ have known mass $Q(X=x)=m>0$. Let $(X_i,Y_i)_{i\ge0}$ be i.i.d. with law $Q$, let $N\ge1$, and consider the estimator
--   $$\hat\eta=\frac{1}{m}\cdot\frac{\#\{i<N:(X_i,Y_i)=(x,1)\}}{N}$$
--   of $\eta=Q(Y=1\mid X=x)$. Then for every $t>0$,
--   $$\Pr\bigl[\,|\hat\eta-\eta|>t\,\bigr]\;\le\;2\exp\bigl(-2N(tm)^2\bigr).$$
--
--   This is Hoeffding's inequality for the $N$ Bernoulli indicators $1\{(X_i,Y_i)=(x,1)\}$, whose mean is $Q(\{(x,1)\})=m\eta$.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, p. 16, Lemma B.3 (local estimation), eq. (30)

import Definitions.hex_df.hex_41.Def_SpatialHalfspace_FullLabels_Learning

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

open Classical in
/-- Hoeffding bound for the known-mass estimator of a conditional label probability (local
estimation step of Theorem 5.1 / Lemma B.3). Let `Q` be a probability law on `ℝ^D × {0,1}` and
`x` a feature point with known mass `Q(X = x) = m > 0`. From `N ≥ 1` i.i.d. examples, the
estimator `η̂ = (#{i < N : (X_i, Y_i) = (x, 1)}/N)/m` of `η = Q(Y = 1 | X = x)` satisfies
`Pr[|η̂ − η| > t] ≤ 2 exp(−2N(tm)²)` for every `t > 0`. -/
theorem count_hoeffding {D : ℕ} (Q : Measure (Example D)) [IsProbabilityMeasure Q] (x : Vec D)
    (m : ℝ) (hm : 0 < m) (hmx : Q ({x} ×ˢ Set.univ) = ENNReal.ofReal m) (N : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 < t) :
    iidStream Q {s | t < |(((Finset.range N).filter fun i => s i = (x, true)).card : ℝ) / N / m -
        condProbOne Q x|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * N * (t * m) ^ 2)) := by sorry

end SpatialHalfspace.FullLabels
