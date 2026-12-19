-- Prove2me | Theorems.hex_c0.hex_73.Thm_HumanAIProd_example_C_5
-- name    : HumanAIProd.example_C_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:53.043052+00:00
-- url     : https://prove2.me/theorems/c0731329-bd91-5436-a5f7-a017adfbb444
-- title:
--   Example C.5 — translog p(x) = log x + b(log x)² is nonnegative, increasing, concave and IARA on its regime
-- statement:
--   Let $b>0$ and $p(x)=\log x+b(\log x)^2$ for $x>0$. At every $x>0$ with $\max(2b,1)<2b\log x+1<(\sqrt5+1)b$: $p(x)\ge0$, $p'(x)>0$, $p''(x)<0$ and $A'(x)>0$, where $A=-p''/p'$.
--
--   Differences from the source:
--   - encoding: A(x) = −p''(x)/p'(x) → the platform definition arrowPrattCoefficient p x = −deriv (deriv p) x / deriv p x; reason: the same formula
--   - reading: 'p is nonnegative, increasing, concave, and satisfies IARA' on the regime → pointwise at each x of the regime: p(x) ≥ 0, p'(x) > 0, p''(x) < 0, A'(x) > 0; reason: the proof (p. 40) establishes exactly these pointwise signs
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Example C.5, p. 39

import Definitions.hex_24.hex_7d.Def_MDPFinance_FinancialMarkets_Utility

namespace HumanAIProd

open MDPFinance.FinancialMarkets

/-- Example C.5 (Translog; arXiv:2605.11350v2, p. 39). For `b > 0` and
`p(x) = log x + b (log x)²`, at every `x > 0` with
`max(2b, 1) < 2b log x + 1 < (√5 + 1) b`, `p` is nonnegative, increasing (`p'(x) > 0`), concave
(`p''(x) < 0`) and satisfies IARA (`A'(x) > 0`). -/
theorem example_C_5 (b : ℝ) (hb : 0 < b) (x : ℝ) (hx : 0 < x)
    (hreg1 : max (2 * b) 1 < 2 * b * Real.log x + 1)
    (hreg2 : 2 * b * Real.log x + 1 < (Real.sqrt 5 + 1) * b) :
    0 ≤ Real.log x + b * Real.log x ^ 2 ∧
      0 < deriv (fun y => Real.log y + b * Real.log y ^ 2) x ∧
      deriv (deriv (fun y => Real.log y + b * Real.log y ^ 2)) x < 0 ∧
      0 < deriv (arrowPrattCoefficient (fun y => Real.log y + b * Real.log y ^ 2)) x := by sorry

end HumanAIProd
