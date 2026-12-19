-- Prove2me | Theorems.hex_ba.hex_5d.Thm_PriorAgnosticAgg_two_support_mem_extremePoints
-- name    : PriorAgnosticAgg.two_support_mem_extremePoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:36.669312+00:00
-- url     : https://prove2.me/theorems/ba5d4d8a-50ec-5d96-b8c9-e20a14ea9c99
-- title:
--   Two-point mean-$\lambda$ laws are extreme points of $K(\lambda)$
-- statement:
--   Let $K(\lambda)$ be the convex set of probability measures on $[0,1]$ with mean $\lambda$. If $P\in K(\lambda)$ is carried by at most two points, $P(\{a,b\}^{c})=0$, then $P$ is an extreme point of $K(\lambda)$: whenever $P=sP_1+tP_2$ with $s,t>0$, $s+t=1$ and $P_1,P_2\in K(\lambda)$, necessarily $P_1=P$.
--
--   Together with the converse this identifies the extreme points of $K(\lambda)$ as exactly its two-point (and one-point) laws: the binary-signal information structures of Lemma 3.3.
--
--   **Formalization Note** Extreme points are taken with respect to convex combinations with weights in $\mathbb R_{\ge0}$ (`Set.extremePoints ℝ≥0`).
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3 / Eqn. (6), pp. 10-11 (extreme points of K(lambda_2) and the subset K_2(lambda_2) of measures supported on at most two points)

import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PriorAgnosticAgg
theorem two_support_mem_extremePoints (lam : ℝ) (P : Measure ℝ)
    (hK : P ∈ {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam})
    (a b : ℝ) (hab : P {a, b}ᶜ = 0) :
    P ∈ Set.extremePoints ℝ≥0
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam} := by sorry
end PriorAgnosticAgg
