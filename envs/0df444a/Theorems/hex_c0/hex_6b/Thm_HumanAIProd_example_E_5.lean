-- Prove2me | Theorems.hex_c0.hex_6b.Thm_HumanAIProd_example_E_5
-- name    : HumanAIProd.example_E_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:40.836279+00:00
-- url     : https://prove2.me/theorems/c06be7aa-677c-58dc-bd88-88eac5768b95
-- title:
--   Example E.5 — Condition E.4 holds on the class Ω; Gaussian and expo-power production (corrected: x > 0 for expo-power)
-- statement:
--   1. Let $(p,c)$ satisfy the Appendix E standing assumptions and lie in $\Omega$: $p,c\in C^3$, $A'(x)\ge B_1$ for all $x\ge0$ and $\limsup_{e\to\infty}c''(e)/c'(e)\le B_2$ for some $B_1,B_2>0$. Then Condition E.4 holds.
--   2. The Gaussian production function $p(x)=\int_0^x e^{-t^2}dt$ is $C^3$ and has $A'(x)\ge B_1>0$ for all $x\ge0$.
--   3. The expo-power production function $p(x)=1-e^{-x^2}$ is $C^3$ and has $A'(x)\ge B_1>0$ for all $x>0$.
--
--   The paper states clause 3 for all $x\ge0$, which fails at $x=0$; see the differences below.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: lim_{x→∞} p'(x) < lim_{x→∞} c'(x) → p'(x) < c'(e) for some x, e ≥ 0; reason: p' decreases and c' increases to its limit, so inf p' < sup c' is the same statement
--   - encoding: A(x) = −p''(x)/p'(x) → the platform definition arrowPrattCoefficient p x = −deriv (deriv p) x / deriv p x; reason: the same formula
--   - encoding: C³(ℝ≥0) and limsup_{e→∞} c''(e)/c'(e) ≤ B₂ → ContDiff ℝ 3 on ℝ; for every ε > 0, eventually c''(e)/c'(e) ≤ B₂ + ε; reason: extension to ℝ as for the other functions; the limsup bound is written in its ε-form
--   - reading: 'any cost function whose growth in the tail is at most exponential' is in Ω → no separate clause: the cost condition of Ω (limsup c''/c' ≤ B₂) is the reading of 'at most exponential growth'; reason: the informal phrase is made precise by the Ω condition itself, so it adds no statement beyond clause 1
--   - correction: expo-power p(x) = 1 − e^{−x²} satisfies A'(x) ≥ B₁ for all x ≥ 0 → for all x > 0; reason: p'(0) = 0, so A(0) = −p''(0)/p'(0) is undefined; on x > 0, A(x) = 2x − 1/x and A'(x) = 2 + 1/x² ≥ 2
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Example E.5, p. 48

import Definitions.hex_33.hex_67.Def_HumanAIProd_Convex

namespace HumanAIProd

open MDPFinance.FinancialMarkets

/-- Example E.5 (arXiv:2605.11350v2, p. 48), corrected for the expo-power clause.
1. Condition E.4 holds for every `(p, c)` satisfying the Appendix E standing assumptions in the
   class `Ω`: `p, c ∈ C³`, `A'(x) ≥ B₁ > 0` for all `x ≥ 0` and
   `limsup_{e→∞} c''(e)/c'(e) ≤ B₂` for some `B₂ > 0`.
2. The Gaussian production function `p(x) = ∫₀ˣ exp(−t²) dt` satisfies the production part of
   `Ω`.
3. The expo-power production function `p(x) = 1 − exp(−x²)` is `C³` and has `A'(x) ≥ B₁ > 0` for
   all `x > 0` (as printed, `x ≥ 0`, it fails at `x = 0`, where `p'(0) = 0` and `A` is undefined). -/
theorem example_E_5 :
    (∀ p c : ℝ → ℝ, IsConvexModel p c → OmegaProd p → OmegaCost c → ConditionE4 p c) ∧
      OmegaProd (fun x => ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) ∧
      (ContDiff ℝ 3 (fun x : ℝ => 1 - Real.exp (-x ^ 2)) ∧
        ∃ B1 : ℝ, 0 < B1 ∧ ∀ x : ℝ, 0 < x →
          B1 ≤ deriv (arrowPrattCoefficient (fun x : ℝ => 1 - Real.exp (-x ^ 2))) x) := by sorry

end HumanAIProd
