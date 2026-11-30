-- Prove2me | Theorems.hex_a7.hex_ff.Thm_NullConeUniformColumns_weighted_response_margin
-- name    : NullConeUniformColumns.weighted_response_margin
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:19:46.451818+00:00
-- url     : https://prove2.me/theorems/a7ffc425-f303-4ecc-86e5-5c9579f62d57
-- title:
--   A retained clock response from a mixed score and rejected-column budget
-- statement:
--   Write $y=y_{\rm in}+y_{\rm out}$ and $d=d_{\rm in}+d_{\rm out}$ in a complex inner-product space. Assume the cross inner products vanish and $\|y_{\rm in}\|\leq1$. If a signal $s$ satisfies $s\leq|\operatorname{Im}\langle y,d\rangle|+e$ and the rejected term satisfies $|\operatorname{Im}\langle y_{\rm out},d_{\rm out}\rangle|\leq b_xb_y$, then
--
--   $$
--   \|d_{\rm in}\|\geq\max\{0,s-e-b_xb_y\}.
--   $$
--
--   This gives a retained-response bound from a measured mixed signal and a certified rejected-score budget.
-- source:
--   Original Prove2Me weighted clock response motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (D.17), https://arxiv.org/html/2611.34924v1#A4.E17.

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

theorem NullConeUniformColumns.weighted_response_margin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]  (yIn yOut dIn dOut : H)
    (orthIn : inner ℂ yIn dOut = 0) (orthOut : inner ℂ yOut dIn = 0)
    (hyIn : ‖yIn‖ ≤ 1) {signal error xBound yBound : ℝ}
    (hSignal : signal ≤ |(inner ℂ (yIn + yOut) (dIn + dOut)).im| + error)
    (hRejected : |(inner ℂ yOut dOut).im| ≤ xBound * yBound) :
    max 0 (signal - error - xBound * yBound) ≤ ‖dIn‖ := by sorry
