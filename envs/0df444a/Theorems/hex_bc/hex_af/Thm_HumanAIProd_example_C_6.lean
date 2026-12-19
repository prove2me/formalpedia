-- Prove2me | Theorems.hex_bc.hex_af.Thm_HumanAIProd_example_C_6
-- name    : HumanAIProd.example_C_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:48:28.044891+00:00
-- url     : https://prove2.me/theorems/bcaf4fd2-e27f-5896-a642-5bee60f4d2bd
-- title:
--   Example C.6 — transcendental p(x) = e^{ax}x^b is nonnegative, increasing, concave and IARA on its regime
-- statement:
--   Let $a<0<b$ and $p(x)=e^{ax}x^b$ for $x>0$. At every $x>0$ with $0<ax+b<\sqrt b$ and $(ax+b)^2>2ax+b$: $p(x)\ge0$, $p'(x)>0$, $p''(x)<0$ and $A'(x)>0$.
--
--   Differences from the source:
--   - encoding: A(x) = −p''(x)/p'(x) → the platform definition arrowPrattCoefficient p x = −deriv (deriv p) x / deriv p x; reason: the same formula
--   - reading: 'p is nonnegative, increasing, concave, and satisfies IARA' on the regime → pointwise at each x of the regime: p(x) ≥ 0, p'(x) > 0, p''(x) < 0, A'(x) > 0; reason: the proof (p. 40) establishes these pointwise signs; the regime need not be an interval
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Example C.6, p. 40

import Definitions.hex_24.hex_7d.Def_MDPFinance_FinancialMarkets_Utility

namespace HumanAIProd

open MDPFinance.FinancialMarkets

/-- Example C.6 (Transcendental multiproduct; arXiv:2605.11350v2, p. 40). For `a < 0 < b` and
`p(x) = e^{ax} x^b`, at every `x > 0` with `0 < ax + b < √b` and `(ax + b)² > 2ax + b`, `p` is
nonnegative, increasing (`p'(x) > 0`), concave (`p''(x) < 0`) and satisfies IARA (`A'(x) > 0`). -/
theorem example_C_6 (a b : ℝ) (ha : a < 0) (hb : 0 < b) (x : ℝ) (hx : 0 < x)
    (hreg1 : 0 < a * x + b) (hreg2 : a * x + b < Real.sqrt b)
    (hreg3 : 2 * a * x + b < (a * x + b) ^ 2) :
    0 ≤ Real.exp (a * x) * x ^ b ∧
      0 < deriv (fun y => Real.exp (a * y) * y ^ b) x ∧
      deriv (deriv (fun y => Real.exp (a * y) * y ^ b)) x < 0 ∧
      0 < deriv (arrowPrattCoefficient (fun y => Real.exp (a * y) * y ^ b)) x := by sorry

end HumanAIProd
