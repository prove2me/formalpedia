-- Prove2me | Theorems.hex_82.hex_a1.Thm_ExPostPrivacy_laplace_difference_tail
-- name    : ExPostPrivacy.laplace_difference_tail
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:37:06.616825+00:00
-- url     : https://prove2.me/theorems/82a1c086-76e0-5389-af47-7c0daa3e00c6
-- title:
--   One-sided tail for an independent Laplace difference
-- statement:
--   If $X$ and $Y$ are independent centered Laplace noises of scales $s>0$ and one respectively, then for every $0<r≤1$ the probability that $2sY-X$ strictly exceeds $2s\log(1/r)$ is at most $r$.
-- source:
--   Supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Proposition C.1. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem laplace_difference_tail (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1) :
    ((PrivLearn.Generic.laplace s).prod (PrivLearn.Generic.laplace 1))
      {z | 2*s*Real.log (1/r) < 2*s*z.2-z.1} ≤ ENNReal.ofReal r := by sorry

end ExPostPrivacy
