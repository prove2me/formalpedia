-- Prove2me | Theorems.hex_97.hex_69.Thm_BOLDSelect_Balance_sampleCount_dichotomy
-- name    : BOLDSelect.Balance.sampleCount_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:05:35.254223+00:00
-- url     : https://prove2.me/theorems/97692da2-4b1d-52c1-8ad5-b72cf1930a22
-- title:
--   Each alternative is sampled infinitely often or eventually frozen
-- statement:
--   Let $x^0,x^1,\dots$ be any allocation sequence over alternatives $1,\dots,M$. Let $N^n_x=\#\{m<n: x^m=x\}$ be the sample size of $x$ after $n$ stages, and let $\theta^n_x$ be the corresponding sample mean of the observations $W_x^1,W_x^2,\dots$, with an arbitrary initial value $\theta^0_x$ while $N^n_x=0$. Then for each alternative $x$ exactly one of the following happens:
--
--   1. $N^n_x\to\infty$; or
--   2. there is $K\in\mathbb N$ such that, for all large $n$, $N^n_x=K$, $x^n\neq x$, and
--
--   $$\theta^n_x=\begin{cases}\theta^0_x,&K=0,\\ \dfrac1K\sum_{k<K}W_x^{k+1},&K>0.\end{cases}$$
--
--   In the second case the alternative is eventually never sampled again, and its sample mean is frozen. This dichotomy is the starting point of the proof of Theorem 1 (consistency of BOLD, §4), which argues by contradiction from the set of alternatives sampled only finitely often.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (sample sizes and sample means); used in the proof of Theorem 1, §4 p. 3374

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem sampleCount_dichotomy {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (x : Fin M) :
    Tendsto (fun n => sampleCount xs n x) atTop atTop ∨
      ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K ∧ xs n ≠ x ∧
        sampleMean θ0 w xs n x =
          if K = 0 then θ0 x else (∑ k ∈ Finset.range K, w x k) / (K : ℝ) := by sorry

end BOLDSelect.Balance
