-- Prove2me | Theorems.hex_9e.hex_e4.Thm_PrescAnalytics_KNN_qRad_tIdx_props
-- name    : PrescAnalytics.KNN.qRad_tIdx_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:22.481396+00:00
-- url     : https://prove2.me/theorems/9ee4f3cb-9add-508a-a33f-b64ac3889e83
-- title:
--   Quantile radius and tie index: $\nu(\bar B(x,r_p))\ge p\ge\nu(B(x,r_p))$ and $n\nu(B)+t\,\nu(S)\in[np,np+1]$
-- statement:
--   Let $\nu$ be a probability measure on $\mathbb R^d$, $x\in\mathbb R^d$ and $0<p<1$. Let $r=r_p(x)=\inf\{r\ge0:\nu(\bar B(x,r))\ge p\}$ and, for $n\in\mathbb N$, $t=\lceil n(p-\nu(B(x,r)))/\nu(S(x,r))\rceil$ (with $t=0$ if the sphere $S(x,r)$ is null). Then
--
--   1. $r\ge0$, $\nu(\bar B(x,r))\ge p$ and $\nu(B(x,r))\le p$;
--   2. $r\le s$ for every $s\ge0$ with $\nu(\bar B(x,s))\ge p$;
--   3. $t\le n$ and
--   $$np\le n\,\nu(B(x,r))+t\,\nu(S(x,r))\le np+1 .$$
--
--   The pair $(r,t)$ is a lexicographic threshold: the samples with distance below $r$, or equal to $r$ and index below $t$, have expected number between $np$ and $np+1$ among $n$ i.i.d. samples, even when the distance distribution has atoms.
-- source:
--   Walk (2010), Theorem 5, p. 24 (nearest-neighbour radii); construction used in the proof of the kNN strong law

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem qRad_tIdx_props {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ qRad ν x p ∧ ENNReal.ofReal p ≤ ν (Metric.closedBall x (qRad ν x p)) ∧
    ν (Metric.ball x (qRad ν x p)) ≤ ENNReal.ofReal p ∧
    (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal p ≤ ν (Metric.closedBall x s) → qRad ν x p ≤ s) ∧
    ∀ n : ℕ, tIdx ν x p n ≤ n ∧
      (n : ℝ) * p ≤ (n : ℝ) * (ν (Metric.ball x (qRad ν x p))).toReal +
        (tIdx ν x p n : ℝ) * (ν (Metric.sphere x (qRad ν x p))).toReal ∧
      (n : ℝ) * (ν (Metric.ball x (qRad ν x p))).toReal +
        (tIdx ν x p n : ℝ) * (ν (Metric.sphere x (qRad ν x p))).toReal ≤ (n : ℝ) * p + 1 := by sorry

end PrescAnalytics.KNN
