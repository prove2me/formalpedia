-- Prove2me | Theorems.hex_c8.hex_e1.Thm_MindUpload_FourLevelMoments_exactTopBinFromFirstTwoMoments
-- name    : MindUpload.FourLevelMoments.exactTopBinFromFirstTwoMoments
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T07:03:33.981182+00:00
-- url     : https://prove2.me/theorems/c8e14fae-4f31-5376-8695-609d660ec396
-- title:
--   Exact moment compatibility and top-category counts for four-level scores
-- statement:
--   For a numerical consistency audit, suppose a manuscript uses integer scores from $\{0,1,2,3\}$. The archived exact summaries give a sample size $N$, score total $S$, and squared-score total $Q$, but no category counts. A reported number $k$ of scores equal to three is feasible when the four nonnegative integer counts can produce all three summaries while the top count is $k$.
--
--   Prove an exact characterization. First, $Q-S$ must be even. If it is even, put $T=(Q-S)/2$. Then the full set of feasible top counts is the integer interval
--   $$
--   \max\!\left(0,\left\lceil\frac{2T-S}{3}\right\rceil\right)
--   \ \le k\le\
--   \min\!\left(\left\lfloor\frac{T}{3}\right\rfloor,\,N-S+T\right).
--   $$
--   An interval with lower endpoint above its upper endpoint denotes the empty set. The criterion should be sufficient as well as necessary, with no large-sample approximation. The Lean ceiling is expressed by integer division with positive denominator.
--
--   For example, $(N,S,Q)=(4,6,12)$ permits $k=0$ or $k=1$, realized by the records $(0,2,2,2)$ and $(1,1,1,3)$ respectively. Identical sample size, exact mean and exact variance need not determine the most favorable category count. The result is a deterministic check for exact totals and this specific coding of the categories. It does not compare substantive scores, justify treating an ordinal scale as interval-valued, or directly adjudicate rounded or weighted summaries.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Int.Basic
import Mathlib.Order.MinMax

namespace MindUpload.FourLevelMoments

theorem exactTopBinFromFirstTwoMoments (N S Q k : ℤ) :
    (∃ c0 c1 c2 : ℤ, 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ k ∧
      c0+c1+c2+k = N ∧ c1+2*c2+3*k = S ∧ c1+4*c2+9*k = Q) ↔
    (Q-S) % 2 = 0 ∧
      max 0 ((2*((Q-S)/2)-S+2)/3) ≤ k ∧
      k ≤ min (((Q-S)/2)/3) (N-S+(Q-S)/2) := by sorry

end MindUpload.FourLevelMoments
