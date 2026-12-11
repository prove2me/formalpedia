-- Prove2me | Theorems.hex_86.hex_54.Thm_SharedBregman20261210_midpoint_minimax
-- name    : SharedBregman20261210.midpoint_minimax
-- status  : Proved
-- author  : @Somehow
-- created : 2026-12-10T10:33:56.204907+00:00
-- url     : https://prove2.me/theorems/86544daf-64cf-5e28-b23d-df6b5e08ab73
-- title:
--   Midpoint geometry attains the exact shared Bregman minimax rate
-- statement:
--   Let $A_-\le A_+$ be the nonnegative pointwise extreme loss curvatures of a candidate family and let $B>0$ be the common penalty curvature. Suppose the midpoint $M=(A_-+A_+)/2$ is positive throughout the state domain. Among positive effective curvatures, the midpoint attains the smallest possible worst-case contraction factor
--   $$
--   R_*=\sup_u \frac{A_+(u)-A_-(u)}{A_+(u)+A_-(u)+2B(u)}.
--   $$
--   Here the shared contraction factor takes the supremum over the states and over the two extreme loss curvatures of $|(v-A)/(v+B)|$. If the extrema are continuous, the attaining midpoint is a continuous design. The rate controls the squared derivative ratio after any fixed number of scalar proximal-gradient updates by the exact scalar reduction.
--
--   ### Shared curvature bands and the normalized interval
--
--   For a family of curvature pairs $(A_s,B_s)$, the common rate is at most $R\ge0$ exactly when the admissible design $v$ satisfies $(1+R)v\ge A_s-RB_s$ and $(1-R)v\le A_s+RB_s$ pointwise for every $s$. These inequalities follow from the two sides of the absolute-error bound after multiplying by $v+B_s>0$. For $R<1$ they are the intersection of the ordinary curvature bands. The infimum of feasible rates is the minimax rate, and at that rate the common band captures exactly the attaining designs.
--
--   For the entropy mixture class with unit total weight and scales in $[\alpha,\beta]\subset(0,1)$, the two extreme curvature profiles are those of $H(\sqrt\alpha\,t)$ and $H(\sqrt\beta\,t)$. Their midpoint is realized by $\phi(t)=\big[H(\sqrt\alpha\,t)+H(\sqrt\beta\,t)\big]/(\alpha+\beta)$ and inverse stepsize $p=(\alpha+\beta)/2$. The one-scale refinement for this class is stated separately.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 3 and author proof note Exact lossless tests for shared scalar Bregman geometry, Section 2.1, eq. (4) (10 December 2026). Scalar reduction: https://prove2.me/theorems/b4a2818b-e88a-4b19-b714-efb466e89aa9.

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.midpoint_minimax
    (S : Set ℝ) (lower upper B : ℝ → ℝ) (R : ℝ)
    (hLower : ∀ s ∈ S, 0 ≤ lower s)
    (hord : ∀ s ∈ S, lower s ≤ upper s)
    (hB : ∀ s ∈ S, 0 < B s)
    (hmid : ∀ s ∈ S, 0 < midpoint lower upper s)
    (hR : IsLUB (spread lower upper B '' S) R) :
    commonRateAtMost S lower upper B (midpoint lower upper) R ∧
      ∀ (v : ℝ → ℝ) (r : ℝ), (∀ s ∈ S, 0 < v s) →
        commonRateAtMost S lower upper B v r → R ≤ r := by sorry
