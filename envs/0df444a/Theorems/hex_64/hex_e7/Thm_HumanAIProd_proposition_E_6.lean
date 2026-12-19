-- Prove2me | Theorems.hex_64.hex_e7.Thm_HumanAIProd_proposition_E_6
-- name    : HumanAIProd.proposition_E_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:40.857098+00:00
-- url     : https://prove2.me/theorems/64e755e0-d417-50af-94b0-7cc4fe00fb41
-- title:
--   Proposition E.6 — convex costs, unreliable AI: p⋆ eventually decreasing under Condition E.4, increasing under DARA
-- statement:
--   Under the Appendix E standing assumptions with $h(s,a)=s+a$, let $s\ge0$, $0<q<1$ and $(1-q)p'(s)\ge c'(0)$, and let $p^\star(s,\bar a,q)=q\,p(s+e^\star+\bar a)+(1-q)p(s+e^\star)$ with $e^\star$ the largest maximizer of $q\,p(s+e+\bar a)+(1-q)p(s+e)-c(e)$.
--   1. If $(p,c)$ satisfies Condition E.4, $p^\star(s,\bar a,q)$ is (strictly) decreasing in $\bar a$ on $[A_0,\infty)$ for some $A_0\ge0$.
--   2. If $p$ satisfies DARA, $p^\star(s,\bar a,q)$ is (strictly) increasing in $\bar a\ge0$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: lim_{x→∞} p'(x) < lim_{x→∞} c'(x) → p'(x) < c'(e) for some x, e ≥ 0; reason: p' decreases and c' increases to its limit, so inf p' < sup c' is the same statement
--   - encoding: A(x) = −p''(x)/p'(x) → the platform definition arrowPrattCoefficient p x = −deriv (deriv p) x / deriv p x; reason: the same formula
--   - encoding: 'decreasing in ā when ā is sufficiently large' → ∃ A₀ ≥ 0, StrictAntiOn on [A₀, ∞); reason: Condition E.4's 'sufficiently large ā' gives the threshold
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition E.6, p. 48

import Definitions.hex_33.hex_67.Def_HumanAIProd_Convex
import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

namespace HumanAIProd

open Set

/-- Proposition E.6 (arXiv:2605.11350v2, p. 48). Under the Appendix E standing assumptions
(strictly concave `p`, strictly convex `c`, `h(s, a) = s + a`), let `s ≥ 0`, `0 < q < 1` and
`(1 − q) p'(s) ≥ c'(0)`.
1. If `(p, c)` satisfies Condition E.4, `p⋆(s, ā, q)` is (strictly) decreasing in `ā` for all
   sufficiently large `ā`.
2. If `p` satisfies DARA, `p⋆(s, ā, q)` is (strictly) increasing in `ā ≥ 0`. -/
theorem proposition_E_6 (p c : ℝ → ℝ) (s q : ℝ) (hpc : IsConvexModel p c) (hs : 0 ≤ s)
    (hq0 : 0 < q) (hq1 : q < 1) (hslope : deriv c 0 ≤ (1 - q) * deriv p s) :
    (ConditionE4 p c →
        ∃ A0 : ℝ, 0 ≤ A0 ∧ StrictAntiOn (fun abar => pstarCq p c s abar q) (Ici A0)) ∧
      (IsDARA p → StrictMonoOn (fun abar => pstarCq p c s abar q) (Ici 0)) := by sorry

end HumanAIProd
