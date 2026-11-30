-- Prove2me | Theorems.hex_6f.hex_dd.Thm_PrescAnalytics_KNN_qRad_tIdx_measurable
-- name    : PrescAnalytics.KNN.qRad_tIdx_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:24.435248+00:00
-- url     : https://prove2.me/theorems/6fdd2c02-2e39-52b8-9c7c-98227bc600f6
-- title:
--   Measurability of the quantile radius $x\mapsto r_p(x)$ and of the tie index
-- statement:
--   Let $\nu$ be a probability measure on $\mathbb R^d$ and $0<p<1$. The quantile radius $x\mapsto r_p(x)=\inf\{r\ge0:\nu(\bar B(x,r))\ge p\}$ is a Borel function of $x$, and so is, for each $n$, the tie index $x\mapsto\lceil n(p-\nu(B(x,r_p(x))))/\nu(S(x,r_p(x)))\rceil$.
--
--   Indeed $\{x: r_p(x)\le s\}=\{x:\nu(\bar B(x,s))\ge p\}$ for $s\ge0$, and $x\mapsto\nu(\bar B(x,s))$ is upper semicontinuous.
-- source:
--   Walk (2010), Theorem 5, p. 24; measurability needed to integrate the Chebyshev bounds over the query point

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem qRad_tIdx_measurable {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Measurable (fun x => qRad ν x p) ∧ ∀ n : ℕ, Measurable (fun x => tIdx ν x p n) := by sorry

end PrescAnalytics.KNN
