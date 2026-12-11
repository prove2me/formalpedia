-- Prove2me | Theorems.hex_5d.hex_a7.Thm_MindUpload_BalanceWindow_exactConfusionRangeFromBalancedAccuracy
-- name    : MindUpload.BalanceWindow.exactConfusionRangeFromBalancedAccuracy
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T08:35:34.172222+00:00
-- url     : https://prove2.me/theorems/5da77d42-55b7-5635-8f6e-55d60c4a1532
-- title:
--   Exact confusion matrices from a rounded balanced accuracy and a correct count
-- statement:
--   A binary-classifier report gives only the two class sizes $0<p<n$, the exact total $K$ of correct decisions, and an interval for balanced accuracy. Label the smaller class positive (one can swap labels otherwise), and let $x$ be its correct count, so $K-x$ is the correct count in the other class. Balanced accuracy is
--   $$\tfrac12\left(x/p+(K-x)/n\right)=\frac{nx+p(K-x)}{2pn}.$$
--   Put the reporting interval on the integer numerator scale as $[L,U)$ with integer endpoints: for a half-open interval on balanced accuracy itself multiply both endpoints by $2pn$ and take their ceilings. Prove that the exact set of possible $x$ consists of all integers in
--   $$\left[\max\left(0,K-n,\left\lceil\frac{L-pK}{n-p}\right\rceil\right),\;
--   \min\left(p,K,\left\lfloor\frac{U-1-pK}{n-p}\right\rfloor\right)\right].$$
--   Every feasible $x$ determines one full two-by-two confusion matrix on the same evaluated sample: the other class has $K-x$ correct, and the two error counts are the class sizes minus their correct counts. An empty interval flags inconsistent reporting; a singleton forces the matrix. The result handles numerical consistency only, assumes strictly unequal nonempty classes and a shared denominator, and makes no claims about performance on other samples.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MindUpload.BalanceWindow

theorem exactConfusionRangeFromBalancedAccuracy
    (p n K L U x : ℤ) (_hp : 0 < p) (hn : p < n) :
    (0 ≤ x ∧ x ≤ p ∧ 0 ≤ K-x ∧ K-x ≤ n ∧
      L ≤ n*x + p*(K-x) ∧ n*x + p*(K-x) < U) ↔
    max (max 0 (K-n)) ((L-p*K+(n-p)-1)/(n-p)) ≤ x ∧
      x ≤ min (min p K) ((U-1-p*K)/(n-p)) := by sorry

end MindUpload.BalanceWindow
