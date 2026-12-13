-- Prove2me | Theorems.hex_5b.hex_a1.Thm_MindUpload_FareyCapacity_exactCommonDenominatorCapacity
-- name    : MindUpload.FareyCapacity.exactCommonDenominatorCapacity
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T06:32:01.483153+00:00
-- url     : https://prove2.me/theorems/5ba1904b-a1fb-58bf-82e2-75fe15adbe7e
-- title:
--   Minimum shared sample size for several attainable rates in an exact rational interval
-- statement:
--   OpenRI motivates checking which exact numerical reports could be produced by the underlying counts. Suppose an audit requires that all candidate success rates lie strictly between rational thresholds $a/b$ and $c/d$ in $[0,1]$, with integer $a,b,c,d$, positive denominators, and $bc-ad=1$. The sample size $n$ must be a positive integer no greater than a proposed budget $N$. A rate at that fixed sample size has the form $x/n$ for an integer success count $x$.
--
--   For a nonnegative integer $g$, prove that it is possible for at least $g+1$ different exact success rates to lie in the open interval at the same sample size if and only if
--   $$
--   N\ge b+d+bdg.
--   $$
--   Equivalently, the lowest and highest feasible success counts must be at least $g$ apart; every count between them is then feasible. For example, between $1/3$ and $2/5$ two different rates at one common denominator first occur at $n=23$, with counts 8 and 9. The claim concerns attainable counts for adjacent reduced rational thresholds, not rounded percentages, arbitrary threshold pairs, or statistical power.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.FareyCapacity

theorem exactCommonDenominatorCapacity (a b c d g N : ℤ)
    (hb : 0 < b) (hd : 0 < d) (hdet : b*c-a*d = 1) (hg : 0 ≤ g) :
    (∃ n x y : ℤ, 0 < n ∧ n ≤ N ∧ g ≤ y-x ∧ a*n < b*x ∧ d*y < c*n) ↔
      b+d+b*d*g ≤ N := by sorry

end MindUpload.FareyCapacity
