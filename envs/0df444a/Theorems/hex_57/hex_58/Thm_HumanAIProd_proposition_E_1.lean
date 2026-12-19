-- Prove2me | Theorems.hex_57.hex_58.Thm_HumanAIProd_proposition_E_1
-- name    : HumanAIProd.proposition_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:21.412683+00:00
-- url     : https://prove2.me/theorems/57580c62-843d-5591-a92d-07f227b248b6
-- title:
--   Proposition E.1 — convex costs: e⋆ decreasing and p⋆ strictly increasing in s + a
-- statement:
--   Under the Appendix E standing assumptions ($p\ge0$ strictly increasing, strictly concave, twice differentiable; $c\ge0$ strictly increasing, strictly convex, twice differentiable; $p'(0)\ge c'(0)$; $\lim p'<\lim c'$) and $h(s,a)=s+a$: for all $s,a,s',a'\ge0$, if $s+a\le s'+a'$ then $e^\star(s',a')\le e^\star(s,a)$, and if $s+a<s'+a'$ then $p^\star(s,a)<p^\star(s',a')$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: lim_{x→∞} p'(x) < lim_{x→∞} c'(x) → p'(x) < c'(e) for some x, e ≥ 0; reason: p' decreases and c' increases to its limit, so inf p' < sup c' is the same statement
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition E.1, p. 45

import Definitions.hex_33.hex_67.Def_HumanAIProd_Convex

namespace HumanAIProd

/-- Proposition E.1 (arXiv:2605.11350v2, p. 45). Under the Appendix E standing assumptions
(strictly concave `p`, strictly convex `c`, `h(s, a) = s + a`), the effort `e⋆(s, a)` is (weakly)
decreasing in `s + a` and the productivity `p⋆(s, a)` is strictly increasing in `s + a`. -/
theorem proposition_E_1 (p c : ℝ → ℝ) (hpc : IsConvexModel p c) :
    ∀ s a s' a' : ℝ, 0 ≤ s → 0 ≤ a → 0 ≤ s' → 0 ≤ a' →
      (s + a ≤ s' + a' → effortC p c s' a' ≤ effortC p c s a) ∧
        (s + a < s' + a' → pstarC p c s a < pstarC p c s' a') := by sorry

end HumanAIProd
